/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Reduction
public import MathlibExt.Algebra.Homology.CyclicNatReindexing
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Tactic

/-!
# The ordinary degrees and the basepoint summand
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CellularCohomology.MooreSmash

variable (p n k : ℕ) (A : Type) [AddCommGroup A]
abbrev reduced := (complex p n k A).extend (ComplexShape.embeddingUpNatAdd (k * n))
abbrev basepoint := (single (ModuleCat ℤ) (ComplexShape.up ℕ) 0).obj (ModuleCat.of ℤ A)
abbrev ordinary := basepoint A ⊞ reduced p n k A

abbrev graded (j : ℕ) : (reduced p n k A).homology (k * n + j) ≅ (complex p n k A).homology j :=
  (complex p n k A).extendHomologyIso (ComplexShape.embeddingUpNatAdd (k * n)) (j := j)
    (by simp [Nat.add_comm])

lemma below (d : ℕ) (h : d < k * n) : IsZero ((reduced p n k A).homology d) :=
  ((complex p n k A).extend_exactAt (ComplexShape.embeddingUpNatAdd (k * n)) d
    (fun i => by rw [ComplexShape.embeddingUpNatAdd_f]; omega)).isZero_homology

private def forgetIso {X Y : ModuleCat.{0} ℤ} (e : X ≅ Y) : X ≃+ Y := e.toLinearEquiv.toAddEquiv

private def parts (d : ℕ) : (ordinary p n k A).homology d ≃+
    (basepoint A).homology d × (reduced p n k A).homology d := by
  let F := homologyFunctor (ModuleCat ℤ) (.up ℕ) d
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  exact forgetIso (F.mapBiprod (basepoint A) (reduced p n k A) ≪≫ ModuleCat.biprodIsoProd _ _)

lemma base_zero (d : ℕ) (hd : 0 < d) : IsZero ((basepoint A).homology d) :=
  isZero_single_obj_homology (.up ℕ) 0 _ d hd.ne'

def ordinaryZero (hn : 0 < n) : (ordinary p n (k + 1) A).homology 0 ≃+ A := by
  haveI := ModuleCat.isZero_iff_subsingleton.mp (below p n (k + 1) A 0 (by positivity))
  letI : Unique ((reduced p n (k + 1) A).homology 0) := uniqueOfSubsingleton 0
  exact (parts p n (k + 1) A 0).trans (AddEquiv.prodUnique.trans
    (singleObjHomologySelfIso (.up ℕ) 0 (ModuleCat.of ℤ A)).toLinearEquiv.toAddEquiv)

def positive (d : ℕ) (hd : 0 < d) : (ordinary p n k A).homology d ≃+
    (reduced p n k A).homology d := by
  haveI := ModuleCat.isZero_iff_subsingleton.mp (base_zero A d hd)
  letI : Unique ((basepoint A).homology d) := uniqueOfSubsingleton 0
  exact (parts p n k A d).trans AddEquiv.uniqueProd

private def numberWords (j : ℕ) : Co (ZMod p) k j ≃+ (Fin (k.choose j) → ZMod p) :=
  (LinearEquiv.piCongrLeft' (ZMod p) (fun _ : Face k j => ZMod p)
    (Fintype.equivFinOfCardEq (face_card k j))).toAddEquiv

/-- **Modular cohomology has one coordinate per reduced product cell.**
In degree $kn+j$ the reduced cellular cohomology of the $k$-fold Moore smash with
coefficients modulo the attaching degree $p$ is $(\mathbb Z/p)^{\binom{k}{j}}$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310. The coordinate count is derived here. -/
def modularGroup (j : ℕ) : (reduced p n k (ZMod p)).homology (k * n + j) ≃+
    (Fin (k.choose j) → ZMod p) := (forgetIso (graded p n k (ZMod p) j)).trans
  ((forgetIso (modCoord p n k j)).trans (numberWords p k j))

/-- **The integral cohomology of a positive smash power of a Moore space.**
Let $k+1$ be the number of factors, $n>0$ their lower dimension and $p>0$ their attaching
degree. The ordinary integral cellular cohomology is $\mathbb Z$ in degree zero. In degree
$(k + 1)n+j+1$ it is $(\mathbb Z/p)^{\binom{k}{j}}$ for $0\le j\le k$. It is zero in all
other positive degrees. For prime $p$ these are elementary abelian $p$-groups.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310. The statement for nonprime positive moduli is derived here. -/
def ordinaryGroup (hp : 0 < p) (j : ℕ) :
    (ordinary p n (k + 1) ℤ).homology ((k + 1) * n + (j + 1)) ≃+ (Fin (k.choose j) → ZMod p) :=
  (positive p n (k + 1) ℤ _ (by omega)).trans ((forgetIso (graded p n (k + 1) ℤ (j + 1))).trans
    ((integralCoord p n k j hp).trans (numberWords p k j)))

lemma ordinary_vanish (hp : 0 < p) (d : ℕ) (hd : 0 < d)
    (h : d ≤ (k + 1) * n ∨ (k + 1) * n + k + 1 < d) :
    IsZero ((ordinary p n (k + 1) ℤ).homology d) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  rcases lt_trichotomy d ((k + 1) * n) with h₁ | rfl | h₂
  · have := ModuleCat.isZero_iff_subsingleton.mp (below p n (k + 1) ℤ d h₁)
    exact (positive p n (k + 1) ℤ d hd).injective.subsingleton
  · have := ModuleCat.isZero_iff_subsingleton.mp (bottom_zero p n k hp)
    let e := (positive p n (k + 1) ℤ _ hd).trans (forgetIso (graded p n (k + 1) ℤ 0))
    exact e.injective.subsingleton
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show (k + 1) * n + 1 ≤ d by omega)
    have hd' : d = (k + 1) * n + (j + 1) := by omega
    obtain rfl := hd'; have hj' : k < j := by omega
    have hk : IsEmpty (Fin (k.choose j)) := by rw [Nat.choose_eq_zero_of_lt hj']; infer_instance
    exact (ordinaryGroup p n k hp j).injective.subsingleton

end CellularCohomology.MooreSmash
