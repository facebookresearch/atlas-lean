/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.PolarizedBoxPotential

/-!
# Polarized-box potential tests

The examples apply `PhyslibExt.Physics.polarized_box_potential` to the unit cube with
constant and linear polarization, and to a box with two coincident faces. The linear
field has volume charge density `-3`; the constant axial field has nonzero surface charge.
An observation point at `(2, 0, 0)` exercises the exterior potential and all its
integrability conclusions.

## Main results

The anonymous examples check volume and face integrability, exterior potential,
charge neutrality, and the orientations of coincident faces.

## References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 10-3, Eqs. (10.12) and (10.16), Section 10-4,
and Section 36-1, Eqs. (36.1)–(36.2).
-/

public section

open MeasureTheory PhyslibExt.Circuits.BoxTerminalFlux

namespace PhyslibExtTest.Circuits.PolarizedBoxPotential

example :
    IntegrableOn (fun _ : Fin 3 → ℝ => (-3 : ℝ)) (Set.Icc 0 1) ∧
    (∀ f : Fin 6, IntegrableOn (boxNormalDensity 0 1 (fun y => y) f)
      (boxFaceDomain 0 1 f)) ∧
    (∫ _ : Fin 3 → ℝ in Set.Icc 0 1, (-3 : ℝ)) +
      (∑ f : Fin 6, boxOutwardFlux 0 1 (fun y => y) f) = 0 := by
  have h := PhyslibExt.Physics.polarized_box_potential 0 1 zero_le_one (fun y => y)
    Set.univ isOpen_univ (Set.subset_univ _) contDiff_id.contDiffOn 1 one_pos
  dsimp only at h
  refine ⟨?_, h.2.1, ?_⟩
  · simpa [fderivDivergence] using h.1
  · simpa [fderivDivergence] using h.2.2.2

example :
    let x : Fin 3 → ℝ := ![2, 0, 0]
    let r := fun y : Fin 3 → ℝ => ‖WithLp.toLp 2 (x - y)‖
    IntegrableOn (fun y => (∑ i : Fin 3, y i * (x i - y i)) / r y ^ 3)
      (Set.Icc (0 : Fin 3 → ℝ) 1) ∧
    IntegrableOn (fun y => (-3 : ℝ) / r y) (Set.Icc (0 : Fin 3 → ℝ) 1) ∧
    (∀ f : Fin 6, IntegrableOn
      (fun u => boxNormalDensity 0 1 (fun y => y) f u / r (boxFaceEmbed 0 1 f u))
      (boxFaceDomain 0 1 f)) ∧
    (1 / (4 * Real.pi)) *
      (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1,
        (∑ i : Fin 3, y i * (x i - y i)) / r y ^ 3) =
      (1 / (4 * Real.pi)) *
        ((∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (-3 : ℝ) / r y) +
          ∑ f : Fin 6, boxOutwardFlux 0 1 (fun y => (1 / r y) • y) f) := by
  have h := PhyslibExt.Physics.polarized_box_potential 0 1 zero_le_one (fun y => y)
    Set.univ isOpen_univ (Set.subset_univ _) contDiff_id.contDiffOn 1 one_pos
  have hx : (![2, 0, 0] : Fin 3 → ℝ) ∉ Set.Icc (0 : Fin 3 → ℝ) 1 := by
    intro hx
    have hx0 := hx.2 0
    norm_num at hx0
  simpa [fderivDivergence] using h.2.2.1 ![2, 0, 0] hx

example :
    let P := fun _ : Fin 3 → ℝ => (Pi.single 0 1 : Fin 3 → ℝ)
    boxNormalDensity 0 1 P 0 0 = -1 ∧
    boxNormalDensity 0 1 P 1 0 = 1 ∧
    (∀ f : Fin 6, IntegrableOn (boxNormalDensity 0 1 P f) (boxFaceDomain 0 1 f)) ∧
    ∑ f : Fin 6, boxOutwardFlux 0 1 P f = 0 := by
  have h := PhyslibExt.Physics.polarized_box_potential 0 1 zero_le_one
    (fun _ => (Pi.single 0 1 : Fin 3 → ℝ)) Set.univ isOpen_univ (Set.subset_univ _)
    contDiff_const.contDiffOn 1 one_pos
  refine ⟨by simp [boxNormalDensity, faceSign, faceIsUpper, faceAxis],
    by simp [boxNormalDensity, faceSign, faceIsUpper, faceAxis], h.2.1, ?_⟩
  simpa [fderivDivergence] using h.2.2.2

example :
    let x : Fin 3 → ℝ := ![2, 0, 0]
    let r := fun y : Fin 3 → ℝ => ‖WithLp.toLp 2 (x - y)‖
    IntegrableOn (fun y => (2 - y 0) / r y ^ 3) (Set.Icc (0 : Fin 3 → ℝ) 1) ∧
    (∀ f : Fin 6, IntegrableOn
      (fun u => boxNormalDensity 0 1 (fun _ => Pi.single 0 1) f u /
        r (boxFaceEmbed 0 1 f u)) (boxFaceDomain 0 1 f)) ∧
    (1 / (4 * Real.pi)) *
      (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, (2 - y 0) / r y ^ 3) =
      (1 / (4 * Real.pi)) *
        ∑ f : Fin 6, boxOutwardFlux 0 1 (fun y => (1 / r y) • Pi.single 0 1) f := by
  have h := PhyslibExt.Physics.polarized_box_potential 0 1 zero_le_one
    (fun _ => (Pi.single 0 1 : Fin 3 → ℝ)) Set.univ isOpen_univ (Set.subset_univ _)
    contDiff_const.contDiffOn 1 one_pos
  have hx : (![2, 0, 0] : Fin 3 → ℝ) ∉ Set.Icc (0 : Fin 3 → ℝ) 1 := by
    intro hx
    have hx0 := hx.2 0
    norm_num at hx0
  have he := h.2.2.1 ![2, 0, 0] hx
  refine ⟨?_, he.2.2.1, ?_⟩
  · simpa [Fin.sum_univ_three] using he.1
  · simpa [fderivDivergence, Fin.sum_univ_three] using he.2.2.2

example :
    let b : Fin 3 → ℝ := ![0, 1, 1]
    let P := fun _ : Fin 3 → ℝ => (Pi.single 0 1 : Fin 3 → ℝ)
    boxFaceEmbed 0 b 0 = boxFaceEmbed 0 b 1 ∧
    boxNormalDensity 0 b P 0 0 = -1 ∧
    boxNormalDensity 0 b P 1 0 = 1 ∧
    ∑ f : Fin 6, boxOutwardFlux 0 b P f = 0 := by
  have hab : (0 : Fin 3 → ℝ) ≤ ![0, 1, 1] := by
    intro i
    fin_cases i <;> norm_num
  have h := PhyslibExt.Physics.polarized_box_potential 0 ![0, 1, 1] hab
    (fun _ => (Pi.single 0 1 : Fin 3 → ℝ)) Set.univ isOpen_univ (Set.subset_univ _)
    contDiff_const.contDiffOn 1 one_pos
  refine ⟨by rfl,
    by simp [boxNormalDensity, faceSign, faceIsUpper, faceAxis],
    by simp [boxNormalDensity, faceSign, faceIsUpper, faceAxis], ?_⟩
  simpa [fderivDivergence] using h.2.2.2

end PhyslibExtTest.Circuits.PolarizedBoxPotential
