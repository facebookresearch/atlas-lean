/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.QuaternionPower.Axes
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Tactic

/-!
# Multiplication and integer powers on the quaternionic three-sphere
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory Metric
open scoped Quaternion MonoidalCategory
namespace AlgebraicTopology.QuaternionPower
local macro "S" : term => `(TopCat.sphere.{0} 3)
local notation "U" => Metric.sphere (0 : ℍ) 1

private def round : S ≃ₜ U := Homeomorph.ulift.trans
  (Quaternion.linearIsometryEquivTuple.symm.toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm]
    exact (Quaternion.linearIsometryEquivTuple.symm.norm_map x).symm ▸ Iff.rfl)

-- Fix the north pole as identity rather than assuming a particular order of Euclidean coordinates.
def chart : S ≃ₜ U := round.trans (Homeomorph.mulLeft (round ((pole 3) PUnit.unit))⁻¹)
lemma chart_pole : chart ((pole 3) PUnit.unit) = 1 := by
  exact inv_mul_cancel (round ((pole 3) PUnit.unit))

def multiply : (S ⊗ S) ⟶ S := TopCat.ofHom
  ⟨fun p => chart.symm (chart p.1 * chart p.2), by fun_prop⟩

@[expose] def power (k : ℤ) : S ⟶ S := TopCat.ofHom
  ⟨fun x => chart.symm ((chart x)^k), chart.symm.continuous.comp (chart.continuous.zpow k)⟩

private lemma left_mul : leftAxis 3 ≫ multiply = CartesianMonoidalCategory.fst S S := by
  apply TopCat.hom_ext; ext x; change chart.symm (chart x.1 * chart ((pole 3) PUnit.unit)) = x.1
  rw [chart_pole, mul_one, Homeomorph.symm_apply_apply]
private lemma right_mul : rightAxis 3 ≫ multiply = CartesianMonoidalCategory.snd S S := by
  apply TopCat.hom_ext; ext x; change chart.symm (chart ((pole 3) PUnit.unit) * chart x.2) = x.2
  rw [chart_pole, one_mul, Homeomorph.symm_apply_apply]

/-- **Multiplication of unit quaternions adds the two third-homology projections.**
View quaternionic multiplication as a map from the product of two three-spheres to a
three-sphere, using a chart carrying the north pole to one. Its action on third singular
homology equals the sum of the maps induced by the two projections.

Source: Derived here for the quaternionic degree calculation posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 10(b), printed pp. 291–292. -/
lemma multiply_homology (R : AddCommGrpCat.{0}) :
    (topH R 3).map multiply = (topH R 3).map (CartesianMonoidalCategory.fst S S) +
      (topH R 3).map (CartesianMonoidalCategory.snd S S) := by
  let F := topH R 3
  calc
    _ = (𝟙 (F.obj (S ⊗ S))) ≫ F.map multiply := (Category.id_comp _).symm
    _ = _ := by rw [← axes R 3 (by decide), Preadditive.add_comp, ← F.map_comp, ← F.map_comp,
                  left_mul, right_mul]

lemma power_action (R : AddCommGrpCat.{0}) (k : ℤ) : (topH R 3).map (power k) = k • 𝟙 _ := by
  let F := topH R 3
  have step (z : ℤ) : F.map (power (z+1)) = F.map (power z) + 𝟙 _ := by
    let pair := CartesianMonoidalCategory.lift (power z) (𝟙 S)
    have hm : power (z+1) = pair ≫ multiply := by
      apply TopCat.hom_ext; ext x; change chart.symm ((chart x)^(z+1)) =
        chart.symm (chart (chart.symm ((chart x)^z)) * chart x)
      rw [Homeomorph.apply_symm_apply, zpow_add_one]
    rw [hm, F.map_comp, multiply_homology, Preadditive.comp_add, ← F.map_comp, ← F.map_comp]
    simp [pair, F]
  have h0 : power 0 = erase 3 := by
    apply TopCat.hom_ext; ext x; change chart.symm ((chart x)^(0 : ℤ)) = (pole 3) PUnit.unit
    rw [zpow_zero, ← chart_pole, Homeomorph.symm_apply_apply]
  induction k using Int.induction_on with
  | zero => rw [h0, zero_zsmul]; exact erase_top R 3 (by decide)
  | succ m ih => rw [step, ih, add_zsmul, one_zsmul]
  | pred m ih =>
    have h := step (-(m : ℤ)-1); rw [sub_add_cancel, ih] at h
    rw [eq_sub_of_add_eq h.symm, sub_zsmul, one_zsmul, sub_eq_add_neg]

end AlgebraicTopology.QuaternionPower
