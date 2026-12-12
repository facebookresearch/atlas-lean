/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Survival ratios from one- and two-tick censored endpoint tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan propagates
and restricts finite walks. The inverse from separately normalized endpoint readings and its
support-dependent ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SurvivalCensoredEndpointScales
open Finset Matrix
variable {I : Type*} [Fintype I]

/-- **Midpoint distribution among paths that survive the next step.** Given the
first surviving transition row $P_i$ and positive per-site survival chances $s$, the
second survival test weights midpoint $j$ by $s_j$. Normalize separately at every start.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan restricts
walks to surviving paths. The site-weighted midpoint row is defined here. -/
noncomputable def tilted (P : Matrix I I ℝ) (s : I → ℝ) : Matrix I I ℝ :=
  fun i j ↦ P i j*s j/(∑ k,P i k*s k)

/-- **Two censored horizons recover relative survival on co-occurring destinations.**
For a finite walk assume the one-step conditional transition table is invertible and its
entries are nonnegative. Compare two positive survival profiles with positive retained
row masses. Equality of two-step conditional endpoint tables is equivalent to proportional
survival ratios on every row support. A full-support row identifies the survival vector
up to a single positive factor. A common rescaling never changes these observations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37; §4.2, restricting walks, pp. 96–97. Vadhan propagates
and restricts finite walks. The inverse for separately normalized endpoint tables and its
support-dependent ambiguity are proved here. -/
theorem fibers [DecidableEq I] (P : Matrix I I ℝ) [Invertible P] (s t : I → ℝ)
    (hs : ∀ j, 0 < s j)
    (us : ∀ i, 0 < ∑ j, P i j * s j) (ut : ∀ i, 0 < ∑ j, P i j * t j) :
    let read := fun w ↦ tilted P w*P
    (read s=read t ↔ ∀ i j k,P i j≠0 → P i k≠0 → s j*t k=t j*s k) ∧
      (∀ o,P o o≠0 → (∀ j,P o j≠0) → read s=read t → ∀ j,t j=(t o/s o)*s j) ∧
      ∀ c : ℝ,0 < c → read (fun j ↦ c*s j)=read s := by
  classical
  intro read
  let u := fun i ↦ ∑ j,P i j*s j; let v := fun i ↦ ∑ j,P i j*t j
  have iff' : read s=read t ↔ ∀ i j k,P i j≠0 → P i k≠0 → s j*t k=t j*s k := by
    constructor
    · intro eq
      have y := congrArg (fun M : Matrix I I ℝ ↦ M*P⁻¹) eq
      change (tilted P s*P)*P⁻¹=(tilted P t*P)*P⁻¹ at y
      simp only [mul_assoc,mul_inv_of_invertible,mul_one] at y
      have rel i j (nz : P i j≠0) : s j*v i=t j*u i := by
        have h := congrFun (congrFun y i) j
        change P i j*s j/u i=P i j*t j/v i at h
        have z := (div_eq_div_iff (us i).ne' (ut i).ne').mp h
        apply mul_left_cancel₀ nz; linear_combination z
      intro i j k jn kn; apply mul_right_cancel₀ (ut i).ne'
      linear_combination t k*rel i j jn-t j*rel i k kn
    · intro h; apply congrArg (fun T : Matrix I I ℝ ↦ T*P); ext i j
      change P i j*s j/u i=P i j*t j/v i
      by_cases z : P i j=0; · simp [z]
      apply (div_eq_div_iff (us i).ne' (ut i).ne').mpr
      have r k : s j*(P i k*t k)=t j*(P i k*s k) := by
        by_cases n : P i k=0; · simp [n]
        linear_combination P i k*h i j k z n
      have e := sum_congr (s₁ := univ) rfl (fun k _ ↦ r k); simp only [← mul_sum] at e
      change s j*v i=t j*u i at e; linear_combination P i j*e
  refine ⟨iff',?_,?_⟩
  · intro o nz all eq j; have h := iff'.mp eq o j o (all j) nz
    field_simp [(hs o).ne']; linear_combination -h
  · intro c pos; apply congrArg (fun T : Matrix I I ℝ ↦ T*P); ext i j
    have eq k : P i k*(c*s k)=c*(P i k*s k) := by ring
    dsimp only [tilted]; simp_rw [eq,← mul_sum]; field_simp [pos.ne',(us i).ne']

end MathlibExt.Probability.SurvivalCensoredEndpointScales
