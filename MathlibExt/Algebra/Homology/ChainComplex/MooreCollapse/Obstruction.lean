/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.MooreCollapse.Classes
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
import Mathlib.Tactic

/-!
# The obstruction to a natural Künneth splitting on cellular complexes
-/

public noncomputable section
open CategoryTheory HomologicalComplex
open scoped MonoidalCategory
namespace ChainComplex.MooreCollapse
variable (m n : ℕ) (hn : 0 < n)

lemma source_order : addOrderOf (sourceClass m n hn 1) = m := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, nsmul_one]; exact (source_zero m n hn _).mpr dvd_rfl
  · have eq := addOrderOf_nsmul_eq_zero (sourceClass m n hn 1)
    rw [← map_nsmul, nsmul_one] at eq
    exact_mod_cast (source_zero m n hn _).mp eq

lemma detected (hn : 0 < n) (hm : 1 < m) : homologyMap (induced m n) (degree n) ≠ 0 := by
  intro h
  have eq := class_image m n hn 1
  rw [h] at eq
  have d := (target_zero m n hn 1).mp eq.symm
  have : (m : ℤ) ≤ 1 := Int.le_of_dvd (by decide) d
  omega

abbrev productHomology := MonoidalCategory.tensorRight (moore m n) ⋙
  homologyFunctor (ModuleCat ℤ) (.down ℕ) (degree n)

/-- **The cellular Künneth splitting cannot be natural in the first factor.**
Fix the reduced Moore cellular complex $M$ of attaching degree $m>1$ and lower degree $n>0$.
On any full subcategory containing $M$ and the single upper sphere cell, the functor
$K\mapsto H_{2n+1}(K\otimes M)$ is not naturally isomorphic to any functor of $H_*(K)$.
Indeed the collapse and zero map agree on graded homology, but not after tensoring with $M$.
In particular the direct sum of the usual tensor and Tor terms cannot be a natural splitting.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 3, printed p. 280. This functorial obstruction is derived on the reduced
cellular chain models; it does not assume a functorial choice of cellular chains for all spaces. -/
theorem no_factorization (hn : 0 < n) (hm : 1 < m)
    (P : ObjectProperty (ChainComplex (ModuleCat.{0} ℤ) ℕ)) (hM : P (moore m n))
    (hS : P (sphere n)) (F : GradedObject ℕ (ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ) :
    ¬ Nonempty ((P.ι ⋙ gradedHomologyFunctor (ModuleCat ℤ) (.down ℕ) ⋙ F) ≅
      (P.ι ⋙ productHomology m n)) := by
  rintro ⟨e⟩
  let X : P.FullSubcategory := ⟨moore m n, hM⟩
  let Y : P.FullSubcategory := ⟨sphere n, hS⟩
  let f : X ⟶ Y := ObjectProperty.homMk (collapse m n)
  let z : X ⟶ Y := ObjectProperty.homMk (0 : moore m n ⟶ sphere n)
  let H := gradedHomologyFunctor (ModuleCat ℤ) (.down ℕ)
  have hz : H.map (P.ι.map f) = H.map (P.ι.map z) := by
    funext k; change homologyMap (collapse m n) k = homologyMap 0 k
    rw [homologyMap_zero, collapse_homology m n (by omega)]
  have a := e.hom.naturality f
  have b := e.hom.naturality z
  change F.map (H.map (P.ι.map f)) ≫ _ = _ at a
  rw [hz] at a
  have w := (cancel_epi (e.hom.app X)).mp (a.symm.trans b)
  change homologyMap (induced m n) (degree n) =
    homologyMap (tensorHom (0 : moore m n ⟶ sphere n) (𝟙 _)) (degree n) at w
  rw [zero_tensorHom, homologyMap_zero] at w
  exact detected m n hn hm w

end ChainComplex.MooreCollapse
