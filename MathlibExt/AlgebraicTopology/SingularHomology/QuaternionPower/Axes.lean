/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Product
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Degree
import Mathlib.Tactic

/-!
# The two coordinate axes in top homology of a product of spheres
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory TopPair
open scoped MonoidalCategory
namespace AlgebraicTopology.QuaternionPower
variable (R : AddCommGrpCat.{0}) (n : ℕ)
local notation "S" => (TopCat.sphere n : TopCat)
abbrev theory := singularHomologyIntData.{0} AddCommGrpCat.{0} R
abbrev topH := (theory R).H (n : ℤ)
abbrev pole := TopCat.sphereBasepoint.{0} n
abbrev erase := TopCat.isTerminalPUnit.from S ≫ pole n
abbrev leftAxis := CartesianMonoidalCategory.fst S S ≫ (ρ_ S).inv ≫ S ◁ pole n
abbrev rightAxis := erase n ▷ S

lemma erase_top (hn : n ≠ 0) : (topH R n).map (erase n) = 0 := by
  have hz := (isZero_singularHomology_punit AddCommGrpCat.{0} R n hn).of_iso
    ((singularHomologyNatToIntIso AddCommGrpCat R n).app (TopCat.of PUnit))
  rw [Functor.map_comp, hz.eq_zero_of_tgt ((topH R n).map (TopCat.isTerminalPUnit.from S)),
    zero_comp]

private lemma erase_zero (hn : n ≠ 0) : ((theory R).H ((n : ℤ) - n)).map (erase n) = 𝟙 _ := by
  rw [sub_self]; let q := singularHomologyNatToIntIso.{0} AddCommGrpCat.{0} R 0
  have : PathConnectedSpace S := pathConnectedSpace_sphere n hn
  let F := (singularHomologyFunctor AddCommGrpCat.{0} 0).obj R
  have h : F.map (erase n) = 𝟙 _ := by
    apply (cancel_mono ((S).singularHomology₀ε R)).mp
    rw [TopCat.singularHomologyMap_comp_singularHomology₀ε, Category.id_comp]
  apply (cancel_mono (q.hom.app S)).mp; exact (q.hom.naturality (erase n)).trans (by
    change _ ≫ F.map (erase n) = 𝟙 _ ≫ _; rw [h, Category.comp_id, Category.id_comp])

/-- **The two axis projections sum to the identity in top sphere-product homology.**
On $S^n\times S^n$ with $n>0$, let each axis map keep one coordinate and replace the other
by the north pole. In degree $n$, the sum of their actions on singular homology with abelian
coefficients is the identity.

Source: Derived here for the quaternionic degree calculation posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 10(b), printed pp. 291–292. The product splitting is background from §3.B,
Example 3B.3, printed pp. 271–272. -/
lemma axes (hn : n ≠ 0) : (topH R n).map (leftAxis n) + (topH R n).map (rightAxis n) = 𝟙 _ := by
  let F := topH R n
  let E := theory R
  let e : F.obj (S ⊗ S) ≅ F.obj S ⊞ (E.H ((n : ℤ) - n)).obj S :=
    (SphereProduct.splitting E n (n : ℤ)).app S
  have l : F.map (leftAxis n) = e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv := by
    change F.map (CartesianMonoidalCategory.fst S S ≫ _) = _
    rw [F.map_comp, ← SphereProduct.splitting_fst S E, ← SphereProduct.inl_splitting_inv S E]
    exact Category.assoc ..
  have r := (SphereProduct.splitting E n (n : ℤ)).hom.naturality (erase n)
  change F.map (rightAxis n) ≫ e.hom = e.hom ≫ biprod.map (F.map (erase n))
    ((E.H ((n : ℤ) - n)).map (erase n)) at r
  rw [erase_top R n hn, erase_zero R n hn] at r
  apply (cancel_mono e.hom).mp; rw [Preadditive.add_comp, l, r]
  simp only [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]
  rw [← Preadditive.comp_add]
  conv_rhs => rw [← Category.comp_id e.hom]
  congr 1; apply biprod.hom_ext
  · simp [Preadditive.add_comp]
  · simp only [Preadditive.add_comp, Category.assoc, BinaryBicone.inl_snd, comp_zero,
      biprod.map_snd, zero_add, Category.id_comp]
    exact Category.comp_id _

end AlgebraicTopology.QuaternionPower
