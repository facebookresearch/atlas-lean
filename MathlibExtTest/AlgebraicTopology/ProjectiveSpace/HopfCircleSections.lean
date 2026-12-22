/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ProjectiveSpace.HopfCircleSections

/-! # Marked tests for projective phase charts and their orientation -/

noncomputable section

open Set Metric Function Projectivization Projectivization.HopfCircle
open scoped LinearAlgebra.Projectivization

namespace HopfCircleTest

private abbrev V := EuclideanSpace ℂ (Fin 3)
private abbrev w : V := WithLp.toLp 2 ![(2 : ℂ), 3 * Complex.I, -4]
private lemma nz : w ≠ 0 := by
  intro eq; have := congrArg (fun v : V => v 0) eq; change (2 : ℂ) = 0 at this; norm_num at this
private abbrev p := mk ℂ w nz
private abbrev c (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℂ) i
private lemma mem (i : Fin 3) : p ∈ affineOpen (c i) := by
  apply (mk_mem_affineOpen (c i) w nz).mpr; fin_cases i
  · exact (by norm_num : (2 : ℂ) ≠ 0)
  · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  · exact (by norm_num : (-4 : ℂ) ≠ 0)

private def quarter : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma first : transition (c 0) (c 1) p = quarter := by
  apply Circle.ext; rw [transition_formula _ _ (mem 0) (mem 1), ratio_mk]
  change (3 * Complex.I / 2) / ((‖(3 : ℂ) * Complex.I / 2‖ : ℝ) : ℂ) = Complex.I
  norm_num [norm_div, norm_mul]; ring

private lemma direct : transition (c 0) (c 2) p = -1 := by
  apply Circle.ext; rw [transition_formula _ _ (mem 0) (mem 2), ratio_mk]
  change ((-4 : ℂ) / 2) / ((‖(-4 : ℂ) / 2‖ : ℝ) : ℂ) = -1
  norm_num [norm_div]

-- The three magnitudes are different. Two quarter-turn transitions give a
-- half-turn; at the marked fiber coordinate -1 the resulting coordinate is +1.
example : transition (c 1) (c 2) p = quarter ∧
    (trivialization (c 0)).coordChange (trivialization (c 2)) p (-1) = 1 := by
  have coc := (transition_cocycle (c 0) (c 1) (c 2)).2 p ⟨⟨mem 0, mem 1⟩, mem 2⟩
  rw [first, direct] at coc
  constructor
  · apply mul_right_cancel (b := quarter)
    exact coc.trans (Circle.ext (by change (-1 : ℂ) = Complex.I * Complex.I; simp))
  · rw [coordChange_eq _ _ (mem 0) (mem 2), direct]; simp

-- Reversing the charts really changes the answer on [1:i].
example : let f := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 0
    let g := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) 1
    ((trivialization f).coordChange (trivialization g) (equator quarter) 1 : ℂ) = Complex.I ∧
    ((trivialization g).coordChange (trivialization f) (equator quarter) 1 : ℂ) = -Complex.I := by
  intro f g; obtain ⟨a, b⟩ := equator_transition quarter 1
  rw [a, b, mul_one, mul_one, Circle.coe_inv]
  exact ⟨rfl, Complex.inv_I⟩

private abbrev line := EuclideanSpace ℂ (Fin 2)
private def north : sphere (0 : line) 1 :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

-- Rotation is faithful even over a coordinate pole. The second chart cannot
-- read that point, while division in the actual fiber product recovers -i.
example : let v := rotate (-quarter) north
    let z : SameLine line := ⟨(north, v), (attaching_rotate (-quarter) north).symm⟩
    division z = -quarter ∧ (fiberProduct z).1 = north ∧
      CellAttachment.attaching line north ∉ affineOpen (EuclideanSpace.proj 1) := by
  intro v z
  refine ⟨((attaching_eq_iff north v).mp z.2).unique (division_spec z) rfl, ?_, ?_⟩
  · exact fiberProduct_fst z
  · rw [show CellAttachment.attaching line north = mk ℂ north.val (ne_zero_of_mem_unit_sphere north)
      from rfl, mk_mem_affineOpen]
    change ¬ EuclideanSpace.single (𝕜 := ℂ) (0 : Fin 2) 1 1 ≠ 0
    simp [EuclideanSpace.single]

example : (∃ s : C(ℙ ℂ (EuclideanSpace ℂ (Fin 1)), sphere (0 : EuclideanSpace ℂ (Fin 1)) 1),
      RightInverse s (CellAttachment.attaching _)) ∧
    ¬ (∃ s : C(ℙ ℂ V, sphere (0 : V) 1), RightInverse s (CellAttachment.attaching _)) :=
  ⟨(finite_section_iff 0).mpr rfl, fun h => (by decide : 2 ≠ 0) ((finite_section_iff 2).mp h)⟩

end HopfCircleTest
