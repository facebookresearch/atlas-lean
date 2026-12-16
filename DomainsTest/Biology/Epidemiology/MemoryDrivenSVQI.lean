/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MemoryDrivenSVQI

/-!
# Tests for the SVQI model with memory-driven isolation and vaccination

Concrete checks of `Domains.Biology.Epidemiology.MemoryDrivenSVQI`, unfolding the definitions:

* `Params.Admissible`: `P₁` (`b = 5`, `β = 3`, `μ = 1/2`, `γ = 4`, `ρ = 2`, `λ = 7/2`, `σ = 1/3`,
  `q₁ = 6`, `q₂ = 5/2`, `δ = 9`, `α = 3/2`), `P₁` with `σ = 0` and the parameters of Fig. 4 with
  `q₁ = 1/7`, `q₂ = 1/9`, `δ = 1/11` and `α = 1/13`, every value below `1`, are admissible; moving
  one parameter of `P₁` to `0`, or `σ` to `-1/2` or `1`, breaks admissibility.
* `memory`, `IsMemoryKernel`: the memory of `3 + s` at `t = 5` is `22/3` through `f₁(s) = 2 s`
  on `[0, 1]` and `20/3` through `g₂(s) = s / 2` on `[0, 2]`, two memory kernels; `3/2 - s` on
  `[0, 2]`, the constant `-1` on the window `-1`, and `4 - 6 s`, `2 s` with the value `-1` at
  `s = 0` or at `s = 1`, `s` and `4 s` on `[0, 1]` are not.
* `field`, `reproductionNumber`, `dfe`, `IsEquilibrium`: the field of `P₁` at one state; `R₀` of
  `P₁` and `P₂`; `E⁰ = (10, 0, 0, 0)` for `P₁`, an equilibrium, while `(9, 0, 0, 0)` is not.
* `IsEndemicEquilibrium`, `endemicCubic`, `endemicState`: `x₂ = (5/2, 4/3, 3/5, 3)` is an endemic
  equilibrium of `P₂` and `(4, 3/2, 1/3, 1/2)` one of `P₄`; the field of `P₂` at `x₂` with
  memory `5/2` does not vanish; `E⁰` of `P₁` and `(5/2, 4/3, 3/5, 2)` for `P₂` are not endemic
  equilibria; the cubic of `P₁`, the root `3` of the cubic of `P₂`, `endemicState P₁ 2` and
  `endemicState P₂ 3 = x₂`; the parameters of Fig. 4 and `twoEquilibriaParams`.
* `IsSolution`: the paths `u₁` (decaying susceptibles), `u₂` (a kink at `t = 0`), `u₃` (a jump at
  `t = -2`, before the history interval `[-1, 0]`) and the constant path at `x₂`, for `f₁` and for
  `g₂`, are solutions; `u₄` (a point defect at `t = -2`, for `g₂`), `u₅` (a jump at `t = 1`),
  `u₆` (memory `4` at `t = 0`) and `u₇` (memory `2` at `t = 0` and `3` at `t = 2`) are not.
* `feasibleRegion`, `lyapunov`: two states of `Γ` for `P₁` with total `b / μ = 10`, two states
  outside it, and `W` at one state.
* `uniformKernel`, `charFun`, `crossingFun`: the uniform kernel with `T = 2` and `L = 3` inside
  its window, at its ends and outside; `charFun` at `ζ = (log 2) / 2` with `L = 2` and `T = 4`;
  `K(4)` with `L = π / 2`; both for the coefficients `c₁`.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.MemoryDrivenSVQI

open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open Real Set Filter Polynomial
open scoped Topology

private theorem integral_eq_of_hasDerivAt {F g : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g) :
    ∫ x in a..b, g x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hg.intervalIntegrable a b)

/-! ### Parameters -/

/-- **Test parameters with distinct rates.** `b = 5`, `β = 3`, `μ = 1/2`, `γ = 4`, `ρ = 2`,
`λ = 7/2`, `σ = 1/3`, `q₁ = 6`, `q₂ = 5/2`, `δ = 9` and `α = 3/2`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1) (the model it
instantiates). -/
noncomputable def P₁ : Params where
  b := 5
  β := 3
  μ := 1 / 2
  γ := 4
  ρ := 2
  lam := 7 / 2
  σ := 1 / 3
  q₁ := 6
  q₂ := 5 / 2
  δ := 9
  α := 3 / 2

/-- **Test parameters with a rational endemic equilibrium.** `b = 221/12`, `β = 2`, `μ = 1/2`,
`γ = 49/10`, `ρ = 13/10`, `λ = 3/2`, `σ = 1/3`, `q₁ = 16/25`, `q₂ = 1/5`, `δ = 7` and `α = 1/4`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, system (2) (the model it
instantiates). -/
noncomputable def P₂ : Params where
  b := 221 / 12
  β := 2
  μ := 1 / 2
  γ := 49 / 10
  ρ := 13 / 10
  lam := 3 / 2
  σ := 1 / 3
  q₁ := 16 / 25
  q₂ := 1 / 5
  δ := 7
  α := 1 / 4

/-- **Test parameters balanced at a memory value below the prevalence.** `b = 81/2`, `β = 3`,
`μ = 1/2`, `γ = 12`, `ρ = 7/5`, `λ = 5/2`, `σ = 1/3`, `q₁ = 2/3`, `q₂ = 1/5`, `δ = 7` and
`α = 1/4`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1) (the model it
instantiates). -/
noncomputable def P₃ : Params where
  b := 81 / 2
  β := 3
  μ := 1 / 2
  γ := 12
  ρ := 7 / 5
  lam := 5 / 2
  σ := 1 / 3
  q₁ := 2 / 3
  q₂ := 1 / 5
  δ := 7
  α := 1 / 4

/-- **Test parameters with an endemic equilibrium of prevalence `1/2`.** `b = 109/12`, `β = 3`,
`μ = 1/2`, `γ = 71/6`, `ρ = 1/10`, `λ = 3/2`, `σ = 1/3`, `q₁ = 5/6`, `q₂ = 1/5`, `δ = 5` and
`α = 2`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, system (2) (the model it
instantiates). -/
noncomputable def P₄ : Params where
  b := 109 / 12
  β := 3
  μ := 1 / 2
  γ := 71 / 6
  ρ := 1 / 10
  lam := 3 / 2
  σ := 1 / 3
  q₁ := 5 / 6
  q₂ := 1 / 5
  δ := 5
  α := 2

/-- **Endemic equilibrium of `P₂`.** `(S, V, Q, I) = (5/2, 4/3, 3/5, 3)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 3, system (2). -/
noncomputable def x₂ : Fin 4 → ℝ := ![5 / 2, 4 / 3, 3 / 5, 3]

/-- **State balanced for `P₃` at memory `2`.** `(S, V, Q, I) = (4, 3/2, 1/2, 3)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def x₃ : Fin 4 → ℝ := ![4, 3 / 2, 1 / 2, 3]

/-- **Linear test kernel.** `f(s) = 2 s`, with mass `1` on `[0, 1]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
noncomputable def f₁ : ℝ → ℝ := fun s => 2 * s

/-- **Linear test kernel on a window of length `2`.** `g(s) = s / 2`, with mass `1` on `[0, 2]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, assumption (A4). -/
noncomputable def g₂ : ℝ → ℝ := fun s => s / 2

/-! ### Standing assumptions -/

example : P₁.Admissible := by constructor <;> norm_num [P₁]

/-- The boundary value `σ = 0` is admissible. -/
example : ({ P₁ with σ := 0 } : Params).Admissible := by constructor <;> norm_num [P₁]

/-- Admissible parameters all below `1`: those of Fig. 4 with `q₁ = 1/7`, `q₂ = 1/9`, `δ = 1/11`
and `α = 1/13`. -/
example : ({ threeEquilibriaParams with q₁ := 1 / 7, q₂ := 1 / 9, δ := 1 / 11, α := 1 / 13 } :
    Params).Admissible := by
  constructor <;> norm_num [threeEquilibriaParams]

example : ¬ ({ P₁ with b := 0 } : Params).Admissible := fun h => by simpa using h.b_pos
example : ¬ ({ P₁ with β := 0 } : Params).Admissible := fun h => by simpa using h.β_pos
example : ¬ ({ P₁ with μ := 0 } : Params).Admissible := fun h => by simpa using h.μ_pos
example : ¬ ({ P₁ with γ := 0 } : Params).Admissible := fun h => by simpa using h.γ_pos
example : ¬ ({ P₁ with ρ := 0 } : Params).Admissible := fun h => by simpa using h.ρ_pos
example : ¬ ({ P₁ with lam := 0 } : Params).Admissible := fun h => by simpa using h.lam_pos
example : ¬ ({ P₁ with σ := -1 / 2 } : Params).Admissible := fun h => by
  have := h.σ_nonneg; norm_num at this
example : ¬ ({ P₁ with σ := 1 } : Params).Admissible := fun h => by simpa using h.σ_lt_one
example : ¬ ({ P₁ with q₁ := 0 } : Params).Admissible := fun h => by simpa using h.q₁_pos
example : ¬ ({ P₁ with q₂ := 0 } : Params).Admissible := fun h => by simpa using h.q₂_pos
example : ¬ ({ P₁ with δ := 0 } : Params).Admissible := fun h => by simpa using h.δ_pos
example : ¬ ({ P₁ with α := 0 } : Params).Admissible := fun h => by simpa using h.α_pos

/-! ### Memory and kernels -/

/-- The memory of `y(s) = 3 + s` through `f₁` at `t = 5`: `∫₀¹ 2 s (8 - s) ds = 22/3`. -/
example : memory f₁ 1 (fun s => 3 + s) 5 = 22 / 3 := by
  unfold memory f₁
  rw [integral_eq_of_hasDerivAt (F := fun s => 8 * s ^ 2 - 2 / 3 * s ^ 3)
    (fun x => by
      have := ((hasDerivAt_pow 2 x).const_mul 8).sub ((hasDerivAt_pow 3 x).const_mul (2 / 3))
      convert this using 1
      push_cast; ring)
    (by fun_prop)]
  norm_num

theorem isMemoryKernel_f₁ : IsMemoryKernel f₁ 1 := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [uIcc_of_le zero_le_one] at hs
    simp only [f₁]; linarith [hs.1]
  · unfold f₁
    rw [integral_eq_of_hasDerivAt (F := fun s => s ^ 2)
      (fun x => by simpa [mul_comm] using hasDerivAt_pow 2 x) (by fun_prop)]
    norm_num

/-- The memory of `y(s) = 3 + s` through `g₂` on `[0, 2]` at `t = 5`:
`∫₀² (s / 2) (8 - s) ds = 20/3`. -/
example : memory g₂ 2 (fun s => 3 + s) 5 = 20 / 3 := by
  unfold memory g₂
  rw [integral_eq_of_hasDerivAt (F := fun s => 2 * s ^ 2 - s ^ 3 / 6)
    (fun x => by
      have := ((hasDerivAt_pow 2 x).const_mul 2).sub ((hasDerivAt_pow 3 x).div_const 6)
      convert this using 1
      push_cast; ring)
    (by fun_prop)]
  norm_num

theorem isMemoryKernel_g₂ : IsMemoryKernel g₂ 2 := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [uIcc_of_le zero_le_two] at hs
    simp only [g₂]; linarith [hs.1]
  · unfold g₂
    rw [integral_eq_of_hasDerivAt (F := fun s => s ^ 2 / 4)
      (fun x => by
        have := (hasDerivAt_pow 2 x).div_const 4
        convert this using 1; push_cast; ring) (by fun_prop)]
    norm_num

/-- `3/2 - s` is negative at `s = 2`, so it is not a memory kernel on `[0, 2]`. -/
example : ¬ IsMemoryKernel (fun s => 3 / 2 - s) 2 := fun h => by
  have := h.nonneg 2 (by simp [uIcc])
  norm_num at this

/-- The constant `-1` on the window `-1` is not a memory kernel. -/
example : ¬ IsMemoryKernel (fun _ => -1) (-1) := fun h => by
  have := h.nonneg (-1) (by simp [uIcc])
  norm_num at this

/-- `4 - 6 s` is negative at `s = 1`, so it is not a memory kernel on `[0, 1]`. -/
example : ¬ IsMemoryKernel (fun s => 4 - 6 * s) 1 := fun h => by
  have := h.nonneg 1 (by simp [uIcc])
  norm_num at this

/-- A kernel negative at the left end of the window is not a memory kernel. -/
example : ¬ IsMemoryKernel (fun s => if s = 0 then -1 else 2 * s) 1 := fun h => by
  have := h.nonneg 0 (by simp [uIcc])
  norm_num at this

/-- A kernel negative at the right end of the window is not a memory kernel. -/
example : ¬ IsMemoryKernel (fun s => if s = 1 then -1 else 2 * s) 1 := fun h => by
  have := h.nonneg 1 (by simp [uIcc])
  norm_num at this

/-- `s` has mass `1/2` on `[0, 1]`. -/
example : ¬ IsMemoryKernel (fun s => s) 1 := fun h => by
  have h1 := h.integral_eq_one
  rw [integral_eq_of_hasDerivAt (F := fun s => s ^ 2 / 2)
    (fun x => by
      have := (hasDerivAt_pow 2 x).div_const 2
      convert this using 1; push_cast; ring) (by fun_prop)] at h1
  norm_num at h1

/-- `4 s` has mass `2` on `[0, 1]`. -/
example : ¬ IsMemoryKernel (fun s => 4 * s) 1 := fun h => by
  have h1 := h.integral_eq_one
  rw [integral_eq_of_hasDerivAt (F := fun s => 2 * s ^ 2)
    (fun x => by
      have := (hasDerivAt_pow 2 x).const_mul 2
      convert this using 1; push_cast; ring) (by fun_prop)] at h1
  norm_num at h1

/-! ### The vector field, `R₀` and the disease-free state -/

/-- The field of `P₁` at memory `2/5` and the state `(3/4, 5/3, 2/7, 1/6)`. -/
example : field P₁ (2 / 5) ![3 / 4, 5 / 3, 2 / 7, 1 / 6] =
    ![2789 / 420, -29 / 12, -419 / 420, -55 / 168] := by
  funext i
  fin_cases i <;> norm_num [field, P₁]

example : reproductionNumber P₁ = 20 / 3 := by norm_num [reproductionNumber, P₁]

example : reproductionNumber P₂ = 1105 / 81 := by norm_num [reproductionNumber, P₂]

example : dfe P₁ = ![10, 0, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [dfe, P₁]

example : IsEquilibrium P₁ (dfe P₁) := by
  unfold IsEquilibrium
  funext i
  fin_cases i <;> norm_num [field, dfe, P₁]

/-- A state with zero prevalence and the wrong susceptible level is not an equilibrium. -/
example : ¬ IsEquilibrium P₁ ![9, 0, 0, 0] := fun h => by
  have := congrFun h 0
  norm_num [field, P₁] at this

/-! ### Endemic equilibria -/

theorem isEquilibrium_x₂ : IsEquilibrium P₂ x₂ := by
  unfold IsEquilibrium
  funext i
  fin_cases i <;> norm_num [field, x₂, P₂]

example : IsEndemicEquilibrium P₂ x₂ := ⟨isEquilibrium_x₂, by norm_num [x₂]⟩

/-- An endemic equilibrium with prevalence `1/2`, below `1`. -/
example : IsEndemicEquilibrium P₄ ![4, 3 / 2, 1 / 3, 1 / 2] := by
  refine ⟨?_, by norm_num⟩
  unfold IsEquilibrium
  funext i
  fin_cases i <;> norm_num [field, P₄]

/-- The field of `P₂` at `x₂` with the memory replaced by its susceptible level `5/2`. -/
example : field P₂ (5 / 2) x₂ ≠ 0 := fun h => by
  have := congrFun h 0
  norm_num [field, x₂, P₂] at this

/-- The disease-free state of `P₁` is not an endemic equilibrium. -/
example : ¬ IsEndemicEquilibrium P₁ (dfe P₁) := fun h => by
  have := h.2
  norm_num [dfe] at this

/-- A state with positive prevalence that is not an equilibrium. -/
example : ¬ IsEndemicEquilibrium P₂ ![5 / 2, 4 / 3, 3 / 5, 2] := fun h => by
  have := congrFun h.1 0
  norm_num [field, P₂] at this

/-- The endemic cubic of `P₁`, coefficient by coefficient. -/
example : endemicCubic P₁ =
    C (-285 / 8) * X ^ 3 + C (-541 / 8) * X ^ 2 + C (-131 / 2) * X + C (1105 / 12) := by
  have h3 : -P₁.α * P₁.σ * P₁.β * (P₁.β * (P₁.ρ + P₁.μ) + P₁.q₁ * (P₁.ρ + P₁.μ) +
      P₁.μ * P₁.q₂) = -285 / 8 := by norm_num [P₁]
  have hR : reproductionNumber P₁ = 20 / 3 := by norm_num [reproductionNumber, P₁]
  unfold endemicCubic
  rw [h3, hR]
  norm_num [P₁]

example : (endemicCubic P₂).eval 3 = 0 := by
  simp [endemicCubic, reproductionNumber]
  norm_num [P₂]

example : endemicState P₁ 2 = ![99 / 98, 999 / 245, 72 / 49, 2] := by
  funext i
  fin_cases i <;> norm_num [endemicState, reproductionNumber, P₁]

example : endemicState P₂ 3 = x₂ := by
  funext i
  fin_cases i <;> norm_num [endemicState, reproductionNumber, P₂, x₂]

/-- The parameters of Fig. 4. -/
example : threeEquilibriaParams =
    ⟨13 / 25, 1 / 25, 9 / 200, 1 / 10, 1 / 5, 1 / 500, 1 / 2, 510, 30, 140, 270⟩ := rfl

/-- The parameters with two endemic equilibria. -/
example : twoEquilibriaParams =
    ⟨27 / 25, 1 / 2, 1 / 10, 1 / 2, 1 / 10, 1 / 10, 1 / 2, 50, 27, 5, 20⟩ := rfl

/-! ### Solutions -/

private theorem hasDerivWithinAt_of_eq_Ici {u : ℝ → Fin 4 → ℝ} {c : Fin 4 → ℝ} {t : ℝ}
    (h : ∀ s, t ≤ s → u s = c) : HasDerivWithinAt u 0 (Ici t) t :=
  (hasDerivWithinAt_const t (Ici t) c).congr (fun s hs => h s hs) (h t le_rfl)

private theorem not_isSolution_of_eq_Ici {P : Params} {f : ℝ → ℝ} {τ : ℝ}
    {u : ℝ → Fin 4 → ℝ} {c : Fin 4 → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s, t ≤ s → u s = c)
    (hne : field P (memory f τ (fun s => u s 3) t) c ≠ 0) : ¬ IsSolution P f τ u := by
  intro hu
  have h1 := hu.hasDerivWithinAt t ht
  rw [h t le_rfl] at h1
  exact hne (UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici t) h1
    (hasDerivWithinAt_of_eq_Ici h))

private theorem not_continuousWithinAt_of_jump {g : ℝ → ℝ} {s : Set ℝ} {a : ℝ}
    (hj : ∀ δ > 0, ∃ x ∈ s, dist x a < δ ∧ 1 ≤ dist (g x) (g a)) :
    ¬ ContinuousWithinAt g s a := by
  intro hc
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 hc 1 one_pos
  obtain ⟨x, hx, hxa, hg⟩ := hj δ hδ
  exact absurd (h hx hxa) (not_lt.2 hg)

/-- **Decaying susceptible test path.** `t ↦ (10 + 3 e^(-t/2)) • (1, 0, 0, 0)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₁ : ℝ → Fin 4 → ℝ :=
  fun t => (10 + 3 * Real.exp (-(t / 2))) • (![1, 0, 0, 0] : Fin 4 → ℝ)

private theorem memory_u₁ (t : ℝ) : memory f₁ 1 (fun s => u₁ s 3) t = 0 := by
  simp [memory, u₁]

/-- **The decaying test path solves the system.** `u₁` solves the system of `P₁`: its prevalence
vanishes, so the memory does too, and `S' = 5 - S / 2`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
theorem isSolution_u₁ : IsSolution P₁ f₁ 1 u₁ := by
  refine ⟨Continuous.continuousOn ?_, fun t _ => ?_⟩
  · exact (by fun_prop : Continuous fun t : ℝ => 10 + 3 * Real.exp (-(t / 2))).smul
      continuous_const
  rw [memory_u₁]
  have h1 : HasDerivAt (fun x : ℝ => -(x / 2)) (-(1 / 2)) t := by
    simpa using ((hasDerivAt_id' t).div_const 2).fun_neg
  have h2 := ((h1.exp.const_mul 3).const_add 10).smul_const (![1, 0, 0, 0] : Fin 4 → ℝ)
  have hfield : field P₁ 0 (u₁ t) =
      (3 * (Real.exp (-(t / 2)) * -(1 / 2))) • (![1, 0, 0, 0] : Fin 4 → ℝ) := by
    funext i
    fin_cases i
    · simp only [field, P₁, one_div, u₁, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
        Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, Matrix.cons_val, mul_zero,
        sub_zero, zero_mul, add_zero, div_one, Matrix.cons_val_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀, Fin.zero_eta, mul_neg]
      ring
    · simp [field, u₁, P₁]
    · simp [field, u₁, P₁]
    · simp [field, u₁, P₁]
  rw [hfield]
  exact h2.hasDerivWithinAt

/-- **Test path with a kink at `t = 0`.** `t ↦ (10 + 3 min t 0) • (1, 0, 0, 0)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₂ : ℝ → Fin 4 → ℝ :=
  fun t => (10 + 3 * min t 0) • (![1, 0, 0, 0] : Fin 4 → ℝ)

/-- `u₂` solves the system of `P₁`: from `t = 0` on it is the disease-free state. -/
example : IsSolution P₁ f₁ 1 u₂ := by
  refine ⟨Continuous.continuousOn ?_, fun t ht => ?_⟩
  · exact (by fun_prop : Continuous fun t : ℝ => 10 + 3 * min t 0).smul continuous_const
  have hm : memory f₁ 1 (fun s => u₂ s 3) t = 0 := by simp [memory, u₂]
  have he : ∀ s, 0 ≤ s → u₂ s = ![10, 0, 0, 0] := fun s hs => by
    funext i
    fin_cases i <;> simp [u₂, min_eq_right hs]
  rw [hm, he t ht]
  have hc : field P₁ 0 ![10, 0, 0, 0] = 0 := by
    funext i
    fin_cases i <;> norm_num [field, P₁]
  rw [hc]
  exact hasDerivWithinAt_of_eq_Ici fun s hs => he s (ht.trans hs)

/-- **Test path with a jump before the history interval.** `E⁰` of `P₁` from `t = -2` on, `0`
before.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₃ : ℝ → Fin 4 → ℝ := fun t => if t < -2 then 0 else ![10, 0, 0, 0]

/-- `u₃` solves the system of `P₁` with the window `1`. -/
example : IsSolution P₁ f₁ 1 u₃ := by
  have heq : ∀ s, -1 ≤ s → u₃ s = ![10, 0, 0, 0] := fun s hs => by
    simp [u₃, show ¬ s < -2 by linarith]
  refine ⟨continuousOn_const.congr fun s hs => heq s hs, fun t ht => ?_⟩
  have h3 : ∀ s, u₃ s 3 = 0 := fun s => by
    simp only [u₃]
    split_ifs <;> simp
  have hm : memory f₁ 1 (fun s => u₃ s 3) t = 0 := by simp [memory, h3]
  rw [hm, heq t (by linarith)]
  have hc : field P₁ 0 ![10, 0, 0, 0] = 0 := by
    funext i
    fin_cases i <;> norm_num [field, P₁]
  rw [hc]
  exact hasDerivWithinAt_of_eq_Ici fun s hs => heq s (by linarith)

/-- The constant path at the endemic equilibrium `x₂` solves the system of `P₂`. -/
example : IsSolution P₂ f₁ 1 fun _ => x₂ := by
  refine ⟨continuousOn_const, fun t _ => ?_⟩
  have hm : memory f₁ 1 (fun _ => x₂ 3) t = 3 := by
    rw [memory_const isMemoryKernel_f₁]; norm_num [x₂]
  rw [hm]
  have : field P₂ 3 x₂ = 0 := by simpa [IsEquilibrium, x₂] using isEquilibrium_x₂
  rw [this]
  exact hasDerivWithinAt_const t (Ici t) x₂

/-- The constant path at `x₂` also solves the system of `P₂` with the kernel `g₂` on `[0, 2]`. -/
example : IsSolution P₂ g₂ 2 fun _ => x₂ := by
  refine ⟨continuousOn_const, fun t _ => ?_⟩
  have hm : memory g₂ 2 (fun _ => x₂ 3) t = 3 := by
    rw [memory_const isMemoryKernel_g₂]; norm_num [x₂]
  rw [hm]
  have : field P₂ 3 x₂ = 0 := by simpa [IsEquilibrium, x₂] using isEquilibrium_x₂
  rw [this]
  exact hasDerivWithinAt_const t (Ici t) x₂

/-- **Test path with a point defect at `t = -2`.** `E⁰` of `P₁` except at `t = -2`, where
`S = 11`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₄ : ℝ → Fin 4 → ℝ :=
  fun t => if t = -2 then ![11, 0, 0, 0] else ![10, 0, 0, 0]

/-- `u₄` is not a solution for the kernel `g₂` on `[0, 2]`: it is discontinuous at `t = -2`. -/
example : ¬ IsSolution P₁ g₂ 2 u₄ := by
  intro hu
  have hc := (continuous_apply 0).continuousAt.comp_continuousWithinAt
    (hu.continuousOn (-2) (by simp))
  refine not_continuousWithinAt_of_jump (fun δ hδ => ⟨-2 + δ / 2, ?_, ?_, ?_⟩) hc
  · simp only [mem_Ici]; linarith
  · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · have h1 : (-2 + δ / 2 : ℝ) ≠ -2 := by linarith
    simp only [Function.comp_apply, u₄, h1, ite_true, ite_false, Matrix.cons_val_zero,
      Real.dist_eq]
    norm_num

/-- **Test path with a jump at `t = 1`.** `u₁` before `t = 1`, `E⁰` of `P₁` from `t = 1` on.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₅ : ℝ → Fin 4 → ℝ := fun t => if t < 1 then u₁ t else ![10, 0, 0, 0]

/-- `u₅` is not a solution: it is not continuous at `t = 1`. -/
example : ¬ IsSolution P₁ f₁ 1 u₅ := by
  intro hu
  have hc := (continuous_apply 0).continuousAt.comp_continuousWithinAt
    (hu.continuousOn 1 (by simp only [mem_Ici]; norm_num))
  refine not_continuousWithinAt_of_jump
    (fun δ hδ => ⟨1 - min (δ / 2) (1 / 2), ?_, ?_, ?_⟩) hc
  · simp only [mem_Ici]
    have := min_le_right (δ / 2) (1 / 2)
    linarith
  · rw [Real.dist_eq, abs_lt]
    have := min_le_left (δ / 2) (1 / 2)
    have : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    constructor <;> linarith
  · have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hlt : 1 - min (δ / 2) (1 / 2) < 1 := by linarith
    simp only [Function.comp_apply, u₅, hlt, ite_true, lt_irrefl, ite_false, u₁,
      Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one, Real.dist_eq,
      add_sub_cancel_left]
    have he : 1 / 2 ≤ Real.exp (-((1 - min (δ / 2) (1 / 2)) / 2)) := by
      have := Real.add_one_le_exp (-((1 - min (δ / 2) (1 / 2)) / 2))
      have := min_le_right (δ / 2) (1 / 2)
      linarith
    rw [abs_of_pos (by positivity)]
    linarith

/-- **History with rising memory.** The state `x₂` from `t = 0` on, with prevalence
`3 - 3 s / 2` at `s ∈ [-1, 0]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₆ : ℝ → Fin 4 → ℝ :=
  fun t => ![5 / 2, 4 / 3, 3 / 5, 3 - 3 / 2 * max (min t 0) (-1)]

/-- **Memory of the rising history.** The memory of `u₆` at `t = 0` is
`∫₀¹ 2 s (3 + 3 s / 2) ds = 4`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
theorem memory_u₆ : memory f₁ 1 (fun s => u₆ s 3) 0 = 4 := by
  unfold memory f₁ u₆
  have hc : ∫ s in (0 : ℝ)..1,
      2 * s * ![5 / 2, 4 / 3, 3 / 5, 3 - 3 / 2 * max (min (0 - s) 0) (-1)] 3
      = ∫ s in (0 : ℝ)..1, (6 * s + 3 * s ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    have h1 : min (0 - s) 0 = -s := by rw [min_eq_left (by linarith [hs.1])]; ring
    have h2 : max (-s) (-1) = -s := max_eq_left (by linarith [hs.2])
    simp only [Matrix.cons_val, h1, h2]
    ring
  rw [hc, integral_eq_of_hasDerivAt (F := fun s => 3 * s ^ 2 + s ^ 3)
    (fun x => by
      have := ((hasDerivAt_pow 2 x).const_mul 3).add (hasDerivAt_pow 3 x)
      convert this using 1; push_cast; ring) (by fun_prop)]
  norm_num

/-- `u₆` is not a solution of the system of `P₂`: at `t = 0` its memory is `4`, not the
prevalence `3` at which `x₂` is balanced. -/
example : ¬ IsSolution P₂ f₁ 1 u₆ := by
  refine not_isSolution_of_eq_Ici (c := x₂) le_rfl (fun s hs => ?_) ?_
  · funext i
    fin_cases i <;> simp [u₆, x₂, min_eq_right hs]
  · rw [memory_u₆]
    intro h
    have := congrFun h 0
    norm_num [field, x₂, P₂] at this

/-- **History with falling memory.** The state `x₃` from `t = 0` on, with prevalence
`3 + 3 s / 2` at `s ∈ [-1, 0]`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, system (1). -/
noncomputable def u₇ : ℝ → Fin 4 → ℝ :=
  fun t => ![4, 3 / 2, 1 / 2, 3 + 3 / 2 * max (min t 0) (-1)]

/-- At `t = 0` the memory of `u₇` is `2`, at which `x₃` balances the field of `P₃`. -/
example : memory f₁ 1 (fun s => u₇ s 3) 0 = 2 ∧ field P₃ 2 x₃ = 0 := by
  refine ⟨?_, ?_⟩
  · unfold memory f₁ u₇
    have hc : ∫ s in (0 : ℝ)..1,
        2 * s * ![4, 3 / 2, 1 / 2, 3 + 3 / 2 * max (min (0 - s) 0) (-1)] 3
        = ∫ s in (0 : ℝ)..1, (6 * s - 3 * s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have h1 : min (0 - s) 0 = -s := by rw [min_eq_left (by linarith [hs.1])]; ring
      have h2 : max (-s) (-1) = -s := max_eq_left (by linarith [hs.2])
      simp only [Matrix.cons_val, h1, h2]
      ring
    rw [hc, integral_eq_of_hasDerivAt (F := fun s => 3 * s ^ 2 - s ^ 3)
      (fun x => by
        have := ((hasDerivAt_pow 2 x).const_mul 3).sub (hasDerivAt_pow 3 x)
        convert this using 1; push_cast; ring) (by fun_prop)]
    norm_num
  · funext i
    fin_cases i <;> norm_num [field, x₃, P₃]

/-- `u₇` is not a solution of the system of `P₃`: at `t = 2` its memory is the prevalence `3`, at
which `x₃` is not balanced. -/
example : ¬ IsSolution P₃ f₁ 1 u₇ := by
  refine not_isSolution_of_eq_Ici (c := x₃) (t := 2) (by norm_num) (fun s hs => ?_) ?_
  · funext i
    fin_cases i <;> simp [u₇, x₃, min_eq_right (by linarith : (0 : ℝ) ≤ s)]
  · have hm : memory f₁ 1 (fun s => u₇ s 3) 2 = 3 := by
      have h : memory f₁ 1 (fun s => u₇ s 3) 2 = memory f₁ 1 (fun _ => 3) 2 := by
        unfold memory
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le zero_le_one] at hs
        simp [u₇, min_eq_right (by linarith [hs.2] : (0 : ℝ) ≤ 2 - s)]
      rw [h, memory_const isMemoryKernel_f₁]
    rw [hm]
    intro h
    have := congrFun h 0
    norm_num [field, x₃, P₃] at this

/-! ### The region `Γ` and the Lyapunov function -/

/-- A state on the boundary `S + V + Q + I = b / μ = 10` of `Γ` for `P₁`. -/
example : ![4, 3, 2, 1] ∈ feasibleRegion P₁ := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [P₁]

/-- A state of `Γ` for `P₁` with a vanishing component and total `10`. -/
example : ![19 / 2, 0, 1 / 4, 1 / 4] ∈ feasibleRegion P₁ := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [P₁]

example : ![4, 3, 2, 3 / 2] ∉ feasibleRegion P₁ := fun h => by
  have := h.2; norm_num [P₁] at this

example : ![-1, 5, 3, 2] ∉ feasibleRegion P₁ := fun h => by
  have := h.1 0; norm_num at this

example : lyapunov P₁ ![3 / 4, 5 / 3, 2 / 7, 1 / 6] = 120907 / 4704 := by
  norm_num [lyapunov, P₁]

/-! ### The uniform kernel and the characteristic function -/

example : uniformKernel 2 3 3 = 1 / 3 := by norm_num [uniformKernel]
example : uniformKernel 2 3 2 = 0 := by norm_num [uniformKernel]
example : uniformKernel 2 3 5 = 0 := by norm_num [uniformKernel]
example : uniformKernel 2 3 1 = 0 := by norm_num [uniformKernel]
example : uniformKernel 2 3 6 = 0 := by norm_num [uniformKernel]

/-- **Test coefficients.** `A₀ = 19`, `A₁ = 3`, `A₂ = 5`, `A₃ = 7`, `B₀ = 11`, `B₁ = 13` and
`B₂ = 17`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6). -/
noncomputable def c₁ : CharCoeffs where
  A₀ := 19
  A₁ := 3
  A₂ := 5
  A₃ := 7
  B₀ := 11
  B₁ := 13
  B₂ := 17

/-- At `ζ = (log 2) / 2` with `L = 2` and `T = 4`, `e^(-ζ L) = 1/2` and `e^(-ζ T) = 1/4`. -/
example : charFun c₁ 2 4 ((Real.log 2 / 2 : ℝ) : ℂ) =
    ((Real.log 2 / 2 : ℝ) : ℂ) ^ 4 + 7 * ((Real.log 2 / 2 : ℝ) : ℂ) ^ 3 +
      5 * ((Real.log 2 / 2 : ℝ) : ℂ) ^ 2 + 3 * ((Real.log 2 / 2 : ℝ) : ℂ) + 19 +
      (17 * ((Real.log 2 / 2 : ℝ) : ℂ) ^ 2 + 13 * ((Real.log 2 / 2 : ℝ) : ℂ) + 11) /
        (16 * ((Real.log 2 / 2 : ℝ) : ℂ)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e1 : Complex.exp (-((Real.log 2 / 2 : ℝ) : ℂ) * (2 : ℝ)) = 1 / 2 := by
    rw [show -((Real.log 2 / 2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) = ((-Real.log 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have e2 : Complex.exp (-((Real.log 2 / 2 : ℝ) : ℂ) * (4 : ℝ)) = 1 / 4 := by
    rw [show -((Real.log 2 / 2 : ℝ) : ℂ) * ((4 : ℝ) : ℂ) = ((-(2 * Real.log 2)) : ℝ) by
      push_cast; ring, ← Complex.ofReal_exp, Real.exp_neg, ← Real.log_rpow (by norm_num),
      Real.exp_log (by positivity)]
    norm_num
  have hz : ((Real.log 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : Real.log 2 / 2 ≠ 0)
  simp only [charFun, c₁]
  rw [e1, e2]
  generalize ((Real.log 2 / 2 : ℝ) : ℂ) = z at hz ⊢
  push_cast
  field_simp
  ring

/-- At `x = 4` and `L = π / 2`, `1 - cos (√x L) = 1 - cos π = 2`. -/
example : crossingFun c₁ (π / 2) 4 =
    4 ^ 5 + 39 * 4 ^ 4 + 21 * 4 ^ 3 - 181 * 4 ^ 2 + 361 * 4 +
      2 * ((-578 * 16 + 410 * 4 - 242) / (π / 2) ^ 2) := by
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcos : Real.cos (Real.sqrt 4 * (π / 2)) = -1 := by
    rw [hs, show (2 : ℝ) * (π / 2) = π by ring, Real.cos_pi]
  simp only [crossingFun, c₁, hcos]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end DomainsTest.Biology.Epidemiology.MemoryDrivenSVQI
