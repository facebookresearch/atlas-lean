/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Cells
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The reduced cellular cochain complex in excess degrees
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularCohomology.MooreSmash
variable (p n k : ℕ) (A : Type) [AddCommGroup A]

abbrev term (j : ℕ) := ModuleCat.of ℤ (Co A k j)

abbrev cob (j : ℕ) : term k A j ⟶ term k A (j + 1) :=
  ModuleCat.ofHom (p • (operator n k j (A := A))).toIntLinearMap

/-- **The reduced cellular coboundary of a Moore smash power is a signed sum.**
In excess degree $j$ (ordinary degree $kn+j$), cochains are functions on the cells with $j$
upper factors. The coboundary is $pD$. With $s=(-1)^n$, the two components of $D(x,y)$,
indexed by whether the first factor is lower or upper, are $sDx$ and $x-sDy$; in excess
degree zero they are $sDx$ and $x$. For a single factor the map between its cells is $p$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310, with the cellular product boundary in §3.B, Proposition 3B.1,
printed p. 269. The formulas for general attaching degree and additive coefficients are derived. -/
abbrev complex : CochainComplex (ModuleCat ℤ) ℕ := CochainComplex.of (term k A) (cob p n k A) (by
  intro j; apply ModuleCat.hom_ext; ext x : 1
  change p • operator n k (j + 1) (p • operator n k j x) = 0
  rw [map_nsmul]; change p • p • diff n k (j + 1) (diff n k j x) = 0
  rw [square_zero, nsmul_zero, nsmul_zero])

lemma d_apply (j : ℕ) (x : Co A k j) :
    (complex p n k A).d j (j + 1) x = p • diff n k j x := by
  exact ConcreteCategory.congr_hom (CochainComplex.of_d (term k A) (cob p n k A) j) x

variable {A} {B : Type} [AddCommGroup B]

abbrev pointMap {I : Type} (f : A →+ B) : (I → A) →+ (I → B) :=
  f.compLeft I

def map (f : A →+ B) : complex p n k A ⟶ complex p n k B :=
  CochainComplex.ofHom (fun _ => ModuleCat.ofHom (pointMap f).toIntLinearMap) fun j => by
    apply ModuleCat.hom_ext; ext x : 1
    change (complex p n k B).d j (j + 1) (f ∘ x) = f ∘ ((complex p n k A).d j (j + 1) x)
    rw [d_apply, d_apply, diff_natural]; exact (map_nsmul (pointMap f) p _).symm

lemma mod_d (i j : ℕ) : (complex p n k (ZMod p)).d i j = 0 := by
  by_cases e : i+1 = j
  · subst j; apply ModuleCat.hom_ext; ext x t
    change (complex p n k (ZMod p)).d i (i+1) x t = 0
    rw [d_apply]; change p • (diff n k i x t : ZMod p) = 0
    simp [nsmul_eq_mul]
  · exact (complex p n k (ZMod p)).shape _ _ e

def modCoord (j : ℕ) : (complex p n k (ZMod p)).homology j ≅ term k (ZMod p) j :=
  zeroDifferentialHomologyIso _ j (mod_d p n k)

lemma mod_class (j : ℕ) (z : (complex p n k (ZMod p)).cycles j) :
    (modCoord p n k j).hom ((complex p n k (ZMod p)).homologyπ j z) =
      (complex p n k (ZMod p)).iCycles j z := by
  let K := complex p n k (ZMod p)
  have h := zeroDifferentialClassMap_homologyIso K j (mod_d p n k)
  have v := ConcreteCategory.congr_hom h (K.iCycles j z)
  change (modCoord p n k j).hom ((zeroDifferentialClassMap K j _).hom (K.iCycles j z)) = _ at v
  rw [zeroDifferentialClassMap_eq_moduleCatCycleClass] at v
  change (modCoord p n k j).hom ((K.sc j).homologyπ ((K.sc j).cyclesMk _ _)) = _ at v
  have hz : (K.sc j).cyclesMk (K.iCycles j z) (K.moduleCat_d_iCycles_apply j _ z) = z := by
    apply K.moduleCat_iCycles_injective j
    exact ShortComplex.i_cyclesMk (K.sc j) (K.iCycles j z) _
  rwa [hz] at v

end CellularCohomology.MooreSmash
