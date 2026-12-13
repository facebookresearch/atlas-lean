/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.DiffusivelyCoupledOscillators
import Mathlib

/-! # Tests for synchronous invariance and variational splitting

Concrete two-oscillator checks of
`WantedExt.Dynamics.DiffusivelyCoupledOscillators.sync_invariance_variational_splitting`
on a single edge of weight one with unit coupling strength and identity dynamics.
-/

namespace MathlibExtTest.Dynamics.DiffusivelyCoupledOscillators

open WantedExt.Dynamics.DiffusivelyCoupledOscillators
open EndpointMapMultigraph
open Matrix

/-- First endpoint of the single edge joining the two oscillators. -/
private noncomputable def edge1 : Fin 1 → Fin 2 := fun _ => 0

/-- Second endpoint of the single edge joining the two oscillators. -/
private noncomputable def edge2 : Fin 1 → Fin 2 := fun _ => 1

/-- Unit weight on the single edge. -/
private noncomputable def w1 : Fin 1 → ℝ := fun _ => 1

/-- Identity dynamics on one-dimensional oscillators. -/
private noncomputable def fid : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id

-- Synchronized states evolve by the single-oscillator field.
example (s : Fin 1 → ℝ) :
    coupledField edge1 edge2 w1 1 fid fid (fun _ => s) = fun _ => s := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  simpa [fid] using (thm.1 s)

-- The exponential synchronized curve solves the coupled system.
example : IsIntegralCurveOn ((fun t _ _ => Real.exp t) : ℝ → Fin 2 → Fin 1 → ℝ)
    (fun _ => coupledField edge1 edge2 w1 1 fid fid) Set.univ := by
  let s : ℝ → Fin 1 → ℝ := fun t _ => Real.exp t
  have hs : IsIntegralCurveOn s (fun _ => fid) Set.univ := by
    intro t _
    change HasDerivWithinAt s (s t) Set.univ t
    rw [hasDerivWithinAt_pi]
    intro a
    exact (Real.hasDerivAt_exp t).hasDerivWithinAt
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, hdyn, -⟩ := thm
  exact (hdyn Set.univ s).2 hs

-- The derivative of the coupled field at a synchronous state.
example (δ : Fin 2 → Fin 1 → ℝ) :
    fderiv ℝ (coupledField edge1 edge2 w1 1 fid fid) (fun _ _ => (0 : ℝ)) δ
      = linearizedField edge1 edge2 w1 1 fid fid (fun _ _ => (0 : ℝ)) 0 δ := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  exact thm.2.2.1 (fun _ _ => (0 : ℝ)) 0 δ

-- Constant perturbations split through the zero modal field.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (y : Fin 1 → ℝ) :
    linearizedField edge1 edge2 w1 1 fid fid s t (fun _ => y)
      = fun _ => modalField fid fid s t 1 0 y := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, hmodal, -⟩ := thm
  have hev : (laplacian edge1 edge2 w1) *ᵥ (1 : Fin 2 → ℝ) = (0 : ℝ) • 1 := by
    simp [laplacian_mulVec_one]
  simpa using hmodal s t 0 1 hev y

-- A negative number cannot be a Laplacian eigenvalue on a nonzero vector.
example (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ¬ (laplacian edge1 edge2 w1) *ᵥ v = (-1 : ℝ) • v := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, hnonneg, -⟩ := thm
  intro h
  have hle := hnonneg (-1) v h hv
  norm_num at hle

-- The linearized field sends an antisymmetric perturbation to a zero-sum vector.
example (y : Fin 1 → ℝ) :
    ∑ i, linearizedField edge1 edge2 w1 1 fid fid (fun _ _ => (0 : ℝ)) 0 ![y, -y] i
      = 0 := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, hzero, -⟩ := thm
  apply hzero
  simp [Fin.sum_univ_two]

-- The Laplacian has a nonzero vector in its kernel.
example : ∃ q : Fin 2 → ℝ, q ≠ 0 ∧ (laplacian edge1 edge2 w1) *ᵥ q = 0 := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, -, i0, e, lam, hei, heig, hlam0, -, -, -⟩ := thm
  refine ⟨⇑(e i0), ?_, ?_⟩
  · rw [hei]
    refine smul_ne_zero ?_ ?_
    · apply inv_ne_zero
      apply ne_of_gt
      apply Real.sqrt_pos.2
      norm_num
    · intro h
      have h2 : (1 : ℝ) = (0 : ℝ) := congrFun h 0
      exact one_ne_zero h2
  · have h := heig i0
    rw [hlam0] at h
    rw [h]
    simp

-- Projection onto the synchronous mode commutes with the fields.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (δ : Fin 2 → Fin 1 → ℝ) :
    ∃ (i0 : Fin 2) (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      (fun a => ∑ i, ⇑(e i0) i * (linearizedField edge1 edge2 w1 1 fid fid s t δ) i a)
        = modalField fid fid s t 1 0
            (fun a => ∑ i, ⇑(e i0) i * δ i a) := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, -, i0, e, lam, -, -, hlam0, -, -, hproj⟩ := thm
  refine ⟨i0, e, ?_⟩
  have h := hproj s t δ i0
  rwa [hlam0] at h

-- A transverse perturbation splits through the nonzero modal field.
example (s : ℝ → Fin 1 → ℝ) (t : ℝ) (y : Fin 1 → ℝ) :
    linearizedField edge1 edge2 w1 1 fid fid s t (fun i => (![1, -1] : Fin 2 → ℝ) i • y)
      = fun i => (![1, -1] : Fin 2 → ℝ) i • modalField fid fid s t 1 2 y := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, hmodal, -⟩ := thm
  have hev : (laplacian edge1 edge2 w1) *ᵥ (![1, -1] : Fin 2 → ℝ)
      = (2 : ℝ) • (![1, -1] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp [laplacian, orientedIncidence, edge1, edge2, w1, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.of_apply, Function.swap, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  exact hmodal s t 2 (![1, -1] : Fin 2 → ℝ) hev y

-- A transverse basis vector has zero coordinate sum and nonnegative eigenvalue.
example : ∃ (i0 : Fin 2) (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (lam : Fin 2 → ℝ) (k : Fin 2),
    k ≠ i0 ∧ (∑ i, ⇑(e k) i = 0) ∧ 0 ≤ lam k
      ∧ (laplacian edge1 edge2 w1) *ᵥ ⇑(e k) = lam k • ⇑(e k) := by
  have thm := sync_invariance_variational_splitting (m := 1) (N := 2) (ι := Fin 1)
    (le_refl 2) (le_refl 1) edge1 edge2 w1 (fun _ => zero_le_one) 1 fid fid
    contDiff_id contDiff_id
  obtain ⟨-, -, -, -, -, -, i0, e, lam, -, heig, -, hsum0, hnn, -⟩ := thm
  fin_cases i0
  · exact ⟨0, e, lam, 1, by decide, hsum0 1 (by decide), hnn 1, heig 1⟩
  · exact ⟨1, e, lam, 0, by decide, hsum0 0 (by decide), hnn 0, heig 0⟩

end MathlibExtTest.Dynamics.DiffusivelyCoupledOscillators
