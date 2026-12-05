/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanConsistentPessimism

/-!
# Tests for Bellman-consistent pessimism

A two-state, two-action example with discount `1/2` and initial state `0`, where every number
below is exact.

* The Markov decision process `M`: action `a` moves to state `a`; the reward is `0` in state `0`
  and `1/2`, `1` for the actions `0`, `1` in state `1`.
* The policies `π0` (always action `0`) and `π1` (always action `1`), with values
  `V^{π0} = (0, 1/2)` and `V^{π1} = (1, 2)`, so `J(π0) = 0` and `J(π1) = 1`.
* The class `F = {f0, f1}` of their action values `f0 = Q^{π0}` and `f1 = Q^{π1}`, with
  `f0 (s, a)` equal to `0`, `1/4`, `1/2`, `5/4` and `f1 (s, a)` equal to `1/2`, `1`, `1`, `2` at
  `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`.
* The dataset `D` of the two tuples `(0, 1, 0, 1)` and `(1, 1, 1, 1)`, which `M` can produce.

The losses `𝓛(f', f, π; D)` are `0`, `9/16`, `1/16`, `1/4` for `(f', f)` equal to `(f0, f0)`,
`(f1, f0)`, `(f0, f1)`, `(f1, f1)` under `π0`, and `9/64`, `9/64`, `9/16`, `0` under `π1`. So the
empirical Bellman errors are `𝓔(f0, π0) = 0`, `𝓔(f1, π0) = 3/16`, `𝓔(f0, π1) = 0` and
`𝓔(f1, π1) = 0`. With the threshold `ε = 1/8`, the version spaces are `{f0}` for `π0` and `F`
for `π1`; the pessimistic values `min_{f ∈ F_{π,ε}} f(0, π)` are `0` for `π0` and `1/4` for `π1`;
the output is `π1`, and `π0` is not an output. The widths are `0` for `π0` and `3/4` for `π1`,
and the bounds of `IsBellmanConsistentPessimism.sub_le_width` read `0 ≤ 0` and `-1 ≤ 0` for `π0`
and `1/4 ≤ 1` and `0 ≤ 3/4` for `π1`.

An empty version space: for the class `G = {g0, g1}`, under `π0` each function's targets are
fitted exactly by the other function, so `𝓔(g0, π0) = 𝓔(g1, π0) = 1`. With `ε = 1/2` the
version space of `π0` is empty, while that of `π1` contains `g0`, and no policy is an output.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentPessimismTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentPessimism

/-! ## General facts -/

-- With a negative threshold every version space is empty.
example {S A : Type*} [Fintype A] {n : ℕ} (γ ε : ℝ) (hε : ε < 0) (D : Fin n → S × A × ℝ × S)
    (F : Finset (S × A → ℝ)) (hF : F.Nonempty) (π : StochasticPolicy S A) :
    versionSpace γ D F hF ε π = ∅ := by
  ext f
  simp only [mem_versionSpace, Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun hf => hε.trans_le (bellmanError_nonneg hf π)

-- The empty dataset has loss `0`, so every empirical Bellman error is `0`.
example {S A : Type*} [Fintype A] (γ : ℝ) (D : Fin 0 → S × A × ℝ × S) (F : Finset (S × A → ℝ))
    (hF : F.Nonempty) (f' f : S × A → ℝ) (π : StochasticPolicy S A) :
    loss γ D f' f π = 0 ∧ bellmanError γ D F hF f π = 0 := by
  simp [bellmanError, loss]

/-! ## The model -/

/-- Two states and two actions: action `a` moves to state `a`; the reward is `0` in state `0`, and
`1/2` and `1` for the actions `0` and `1` in state `1`. -/
noncomputable def M : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := ![![0, 0], ![1 / 2, 1]] s a
  prob _ a s' := if s' = a then 1 else 0

theorem M_stochastic : M.Stochastic :=
  ⟨fun _ _ _ => by simp only [M]; split_ifs <;> norm_num, fun _ a => by simp [M]⟩

theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num

theorem half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

/-- The policy that always takes action `0`. -/
noncomputable def π0 : StochasticPolicy (Fin 2) (Fin 2) := StochasticPolicy.ofDet fun _ => 0

/-- The policy that always takes action `1`. -/
noncomputable def π1 : StochasticPolicy (Fin 2) (Fin 2) := StochasticPolicy.ofDet fun _ => 1

theorem expect_ofDet (σ : Fin 2 → Fin 2) (f : Fin 2 × Fin 2 → ℝ) (s : Fin 2) :
    (StochasticPolicy.ofDet σ).expect f s = f (s, σ s) := by
  simp [StochasticPolicy.expect, StochasticPolicy.ofDet_prob]

theorem π0_ne_π1 : π0 ≠ π1 := by
  intro h
  have h00 := congrArg (fun π : StochasticPolicy (Fin 2) (Fin 2) => π.prob 0 0) h
  simp [π0, π1, StochasticPolicy.ofDet_prob] at h00

/-- The class `{π0, π1}` of policies. -/
noncomputable def pols : Finset (StochasticPolicy (Fin 2) (Fin 2)) := by
  classical exact {π0, π1}

theorem mem_pols {π : StochasticPolicy (Fin 2) (Fin 2)} : π ∈ pols ↔ π = π0 ∨ π = π1 := by
  simp [pols]

/-- The action value of `π0`: `0`, `1/4`, `1/2`, `5/4` at `(0, 0)`, `(0, 1)`, `(1, 0)`,
`(1, 1)`. -/
noncomputable def f0 : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 1 / 4], ![1 / 2, 5 / 4]] p.1 p.2

/-- The action value of `π1`: `1/2`, `1`, `1`, `2` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def f1 : Fin 2 × Fin 2 → ℝ := fun p => ![![1 / 2, 1], ![1, 2]] p.1 p.2

-- The two functions differ, so `F` has two elements.
theorem f0_ne_f1 : f0 ≠ f1 := by
  intro h
  have h00 := congrFun h (0, 0)
  norm_num [f0, f1] at h00

/-- The class `{f0, f1}` of functions. -/
noncomputable def F : Finset (Fin 2 × Fin 2 → ℝ) := by
  classical exact {f0, f1}

theorem mem_F {f : Fin 2 × Fin 2 → ℝ} : f ∈ F ↔ f = f0 ∨ f = f1 := by
  simp [F]

theorem F_nonempty : F.Nonempty := ⟨f0, mem_F.2 (Or.inl rfl)⟩

theorem inf'_F (g : (Fin 2 × Fin 2 → ℝ) → ℝ) : F.inf' F_nonempty g = min (g f0) (g f1) := by
  classical
  simp [F]

/-- The tuples `(0, 1, 0, 1)` and `(1, 1, 1, 1)`. -/
noncomputable def D : Fin 2 → Fin 2 × Fin 2 × ℝ × Fin 2 := ![(0, 1, 0, 1), (1, 1, 1, 1)]

-- Both tuples have next state `1`, so the loss reads `f` only at `(1, σ 1)`.
theorem loss_D (f' f : Fin 2 × Fin 2 → ℝ) (σ : Fin 2 → Fin 2) :
    loss (1 / 2) D f' f (StochasticPolicy.ofDet σ) =
      ((f' (0, 1) - 1 / 2 * f (1, σ 1)) ^ 2 + (f' (1, 1) - 1 - 1 / 2 * f (1, σ 1)) ^ 2) / 2 := by
  simp only [loss, D, Fin.sum_univ_two, expect_ofDet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat]
  ring

/-! ## The losses and the empirical Bellman errors -/

theorem loss_f0_f0_π0 : loss (1 / 2) D f0 f0 π0 = 0 := by norm_num [π0, loss_D, f0]
theorem loss_f1_f0_π0 : loss (1 / 2) D f1 f0 π0 = 9 / 16 := by norm_num [π0, loss_D, f0, f1]
theorem loss_f0_f1_π0 : loss (1 / 2) D f0 f1 π0 = 1 / 16 := by norm_num [π0, loss_D, f0, f1]
theorem loss_f1_f1_π0 : loss (1 / 2) D f1 f1 π0 = 1 / 4 := by norm_num [π0, loss_D, f1]
theorem loss_f0_f0_π1 : loss (1 / 2) D f0 f0 π1 = 9 / 64 := by norm_num [π1, loss_D, f0]
theorem loss_f1_f0_π1 : loss (1 / 2) D f1 f0 π1 = 9 / 64 := by norm_num [π1, loss_D, f0, f1]
theorem loss_f0_f1_π1 : loss (1 / 2) D f0 f1 π1 = 9 / 16 := by norm_num [π1, loss_D, f0, f1]
theorem loss_f1_f1_π1 : loss (1 / 2) D f1 f1 π1 = 0 := by norm_num [π1, loss_D, f1]

theorem bellmanError_f0_π0 : bellmanError (1 / 2) D F F_nonempty f0 π0 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_f0_π0, loss_f1_f0_π0]

theorem bellmanError_f1_π0 : bellmanError (1 / 2) D F F_nonempty f1 π0 = 3 / 16 := by
  norm_num [bellmanError, inf'_F, loss_f0_f1_π0, loss_f1_f1_π0]

theorem bellmanError_f0_π1 : bellmanError (1 / 2) D F F_nonempty f0 π1 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_f0_π1, loss_f1_f0_π1]

theorem bellmanError_f1_π1 : bellmanError (1 / 2) D F F_nonempty f1 π1 = 0 := by
  norm_num [bellmanError, inf'_F, loss_f0_f1_π1, loss_f1_f1_π1]

/-! ## The version spaces and the pessimistic choice at `ε = 1/8` -/

theorem versionSpace_π0 :
    ∀ f, f ∈ versionSpace (1 / 2) D F F_nonempty (1 / 8) π0 ↔ f = f0 := by
  intro f
  rw [mem_versionSpace, mem_F]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · rw [bellmanError_f1_π0] at h
      norm_num at h
  · rintro rfl
    exact ⟨Or.inl rfl, by rw [bellmanError_f0_π0]; norm_num⟩

theorem versionSpace_π1 :
    ∀ f, f ∈ versionSpace (1 / 2) D F F_nonempty (1 / 8) π1 ↔ f = f0 ∨ f = f1 := by
  intro f
  rw [mem_versionSpace, mem_F]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by rw [bellmanError_f0_π1]; norm_num⟩
    · exact ⟨Or.inr rfl, by rw [bellmanError_f1_π1]; norm_num⟩

-- The version space of `π0` misses `f1`, which lies in that of `π1`.
example : f1 ∉ versionSpace (1 / 2) D F F_nonempty (1 / 8) π0 :=
  fun h => f0_ne_f1 ((versionSpace_π0 f1).1 h).symm

theorem expect_π0 (f : Fin 2 × Fin 2 → ℝ) : π0.expect f 0 = f (0, 0) := expect_ofDet _ f 0

theorem expect_π1 (f : Fin 2 × Fin 2 → ℝ) : π1.expect f 0 = f (0, 1) := expect_ofDet _ f 0

/-- The maximizers: `f0` in the version space of `π0` and `f1` otherwise. -/
noncomputable def fmax (π : StochasticPolicy (Fin 2) (Fin 2)) : Fin 2 × Fin 2 → ℝ := by
  classical exact if π = π0 then f0 else f1

theorem fmax_π0 : fmax π0 = f0 := by simp [fmax]

theorem fmax_π1 : fmax π1 = f1 := by simp [fmax, π0_ne_π1.symm]

-- `π1`, with the minimizer `f0` for both policies, is an output.
theorem isBellmanConsistentPessimism_π1 :
    IsBellmanConsistentPessimism (1 / 2) 0 pols F F_nonempty D (1 / 8) π1 (fun _ => f0) fmax := by
  refine ⟨mem_pols.2 (Or.inr rfl), ?_, ?_, ?_, ?_, ?_⟩
  · rintro π hπ
    rcases mem_pols.1 hπ with rfl | rfl
    · exact (versionSpace_π0 f0).2 rfl
    · exact (versionSpace_π1 f0).2 (Or.inl rfl)
  · rintro π hπ f hf
    rcases mem_pols.1 hπ with rfl | rfl
    · rw [(versionSpace_π0 f).1 hf]
    · rcases (versionSpace_π1 f).1 hf with rfl | rfl
      · exact le_rfl
      · norm_num [expect_π1, f0, f1]
  · rintro π hπ
    rcases mem_pols.1 hπ with rfl | rfl
    · rw [fmax_π0]
      exact (versionSpace_π0 f0).2 rfl
    · rw [fmax_π1]
      exact (versionSpace_π1 f1).2 (Or.inr rfl)
  · rintro π hπ f hf
    rcases mem_pols.1 hπ with rfl | rfl
    · rw [fmax_π0, (versionSpace_π0 f).1 hf]
    · rw [fmax_π1]
      rcases (versionSpace_π1 f).1 hf with rfl | rfl
      · norm_num [expect_π1, f0, f1]
      · exact le_rfl
  · rintro π hπ
    rcases mem_pols.1 hπ with rfl | rfl
    · norm_num [expect_π0, expect_π1, f0]
    · exact le_rfl

-- The pessimistic value of `π1` is `1/4`, the width of its version space is `3/4`, and the width
-- for `π0` is `0`.
example : π1.expect f0 0 = 1 / 4 := by norm_num [expect_π1, f0]

example : π1.expect (fmax π1 - f0) 0 = 3 / 4 := by
  rw [fmax_π1, expect_π1]
  norm_num [f0, f1]

example : π0.expect (fmax π0 - f0) 0 = 0 := by
  rw [fmax_π0, expect_π0]
  simp

-- `π0`, with pessimistic value `0`, is not an output, whatever minimizers and maximizers are
-- given.
theorem not_isBellmanConsistentPessimism_π0 (fmin fmax' : StochasticPolicy (Fin 2) (Fin 2) →
    Fin 2 × Fin 2 → ℝ) :
    ¬ IsBellmanConsistentPessimism (1 / 2) 0 pols F F_nonempty D (1 / 8) π0 fmin fmax' := by
  intro h
  have h0 := (versionSpace_π0 _).1 (h.fmin_mem π0 (mem_pols.2 (Or.inl rfl)))
  have h1 := (versionSpace_π1 _).1 (h.fmin_mem π1 (mem_pols.2 (Or.inr rfl)))
  have hle := h.le_output π1 (mem_pols.2 (Or.inr rfl))
  rw [expect_π1, expect_π0, h0] at hle
  rcases h1 with h1 | h1 <;> rw [h1] at hle <;> norm_num [f0, f1] at hle

-- So every output is `π1`.
example (πhat : StochasticPolicy (Fin 2) (Fin 2))
    (fmin fmax' : StochasticPolicy (Fin 2) (Fin 2) → Fin 2 × Fin 2 → ℝ)
    (h : IsBellmanConsistentPessimism (1 / 2) 0 pols F F_nonempty D (1 / 8) πhat fmin fmax') :
    πhat = π1 := by
  rcases mem_pols.1 h.output_mem with rfl | rfl
  · exact absurd h (not_isBellmanConsistentPessimism_π0 fmin fmax')
  · rfl

/-! ## The values, and the bounds on the lower confidence and the regret -/

theorem stochValue_π0 :
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 = ![0, 1 / 2] := by
  refine (eq_stochValue M_stochastic half_nonneg half_lt_one π0 fun s => ?_).symm
  fin_cases s <;> norm_num [π0, StochasticPolicy.ofDet_prob, qValue, M]

theorem stochValue_π1 :
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 = ![1, 2] := by
  refine (eq_stochValue M_stochastic half_nonneg half_lt_one π1 fun s => ?_).symm
  fin_cases s <;> norm_num [π1, StochasticPolicy.ofDet_prob, qValue, M]

theorem stochQValue_π0 :
    Function.uncurry (stochQValue M_stochastic half_nonneg half_lt_one π0) = f0 := by
  funext ⟨s, a⟩
  simp only [Function.uncurry_apply_pair, stochQValue, qValue, stochValue_π0]
  fin_cases s <;> fin_cases a <;> norm_num [M, f0]

theorem stochQValue_π1 :
    Function.uncurry (stochQValue M_stochastic half_nonneg half_lt_one π1) = f1 := by
  funext ⟨s, a⟩
  simp only [Function.uncurry_apply_pair, stochQValue, qValue, stochValue_π1]
  fin_cases s <;> fin_cases a <;> norm_num [M, f1]

-- `J(π0) = 0` and `J(π1) = 1`.
example : stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 = 0 := by
  rw [stochValue_π0]
  simp

example : stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 = 1 := by
  rw [stochValue_π1]
  simp

-- The hypothesis `Q^π ∈ F_{π,ε}` holds for both policies.
theorem stochQValue_mem_versionSpace :
    ∀ π ∈ pols, Function.uncurry (stochQValue M_stochastic half_nonneg half_lt_one π) ∈
      versionSpace (1 / 2) D F F_nonempty (1 / 8) π := by
  rintro π hπ
  rcases mem_pols.1 hπ with rfl | rfl
  · rw [stochQValue_π0]
    exact (versionSpace_π0 f0).2 rfl
  · rw [stochQValue_π1]
    exact (versionSpace_π1 f1).2 (Or.inr rfl)

-- For the comparator `π0`, the bounds read `0 ≤ 0`, which is tight, and `0 - 1 ≤ 0`.
example : π0.expect f0 0 ≤ stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 ∧
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 -
        stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 ≤
      π0.expect (fmax π0 - f0) 0 :=
  isBellmanConsistentPessimism_π1.sub_le_width M_stochastic half_nonneg half_lt_one
    stochQValue_mem_versionSpace (mem_pols.2 (Or.inl rfl))

example : π0.expect f0 0 = 0 ∧ π0.expect (fmax π0 - f0) 0 = 0 ∧
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 -
        stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 = -1 := by
  refine ⟨by simp [expect_π0, f0], by rw [fmax_π0, expect_π0]; simp, ?_⟩
  rw [stochValue_π0, stochValue_π1]
  norm_num

-- The pessimistic value `1/4` of `π1` is the minimum of `f(0, π1)` over its version space.
example : π1.expect f0 0 = (versionSpace (1 / 2) D F F_nonempty (1 / 8) π1).inf'
    ⟨f0, (versionSpace_π1 f0).2 (Or.inl rfl)⟩ fun f => π1.expect f 0 :=
  isBellmanConsistentPessimism_π1.expect_fmin_eq_inf' (mem_pols.2 (Or.inr rfl))

-- The lower bound needs no output: the minimum of `f(0, π0)` over the version space of `π0` is
-- at most `J(π0)`.
example : (versionSpace (1 / 2) D F F_nonempty (1 / 8) π0).inf'
    ⟨_, stochQValue_mem_versionSpace π0 (mem_pols.2 (Or.inl rfl))⟩ (fun f => π0.expect f 0) ≤
      stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π0 0 :=
  inf'_versionSpace_le_stochValue M_stochastic half_nonneg half_lt_one
    (stochQValue_mem_versionSpace π0 (mem_pols.2 (Or.inl rfl)))

-- For the comparator `π1`, they read `1/4 ≤ 1` and `1 - 1 ≤ 3/4`.
example : π1.expect f0 0 ≤ stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 ∧
    stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 -
        stochValue M (1 / 2) M_stochastic half_nonneg half_lt_one π1 0 ≤
      π1.expect (fmax π1 - f0) 0 :=
  isBellmanConsistentPessimism_π1.sub_le_width M_stochastic half_nonneg half_lt_one
    stochQValue_mem_versionSpace (mem_pols.2 (Or.inr rfl))

/-! ## An empty version space -/

/-- `0`, `0`, `2`, `1` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def g0 : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 0], ![2, 1]] p.1 p.2

/-- `0`, `1`, `0`, `2` at `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
noncomputable def g1 : Fin 2 × Fin 2 → ℝ := fun p => ![![0, 1], ![0, 2]] p.1 p.2

/-- The class `{g0, g1}` of functions. -/
noncomputable def G : Finset (Fin 2 × Fin 2 → ℝ) := by
  classical exact {g0, g1}

theorem mem_G {f : Fin 2 × Fin 2 → ℝ} : f ∈ G ↔ f = g0 ∨ f = g1 := by
  simp [G]

theorem G_nonempty : G.Nonempty := ⟨g0, mem_G.2 (Or.inl rfl)⟩

theorem inf'_G (g : (Fin 2 × Fin 2 → ℝ) → ℝ) : G.inf' G_nonempty g = min (g g0) (g g1) := by
  classical
  simp [G]

-- Under `π0`, the targets of `g0` are `(1, 2)`, which `g1` fits exactly, and those of `g1` are
-- `(0, 1)`, which `g0` fits exactly; so both empirical Bellman errors are `1`.
theorem bellmanError_g0_π0 : bellmanError (1 / 2) D G G_nonempty g0 π0 = 1 := by
  norm_num [bellmanError, inf'_G, π0, loss_D, g0, g1]

theorem bellmanError_g1_π0 : bellmanError (1 / 2) D G G_nonempty g1 π0 = 1 := by
  norm_num [bellmanError, inf'_G, π0, loss_D, g0, g1]

theorem versionSpace_G_π0 : versionSpace (1 / 2) D G G_nonempty (1 / 2) π0 = ∅ := by
  ext f
  simp only [mem_versionSpace, mem_G, Finset.notMem_empty, iff_false, not_and, not_le]
  rintro (rfl | rfl)
  · rw [bellmanError_g0_π0]; norm_num
  · rw [bellmanError_g1_π0]; norm_num

-- Under `π1`, `𝓛(g0, g0, π1; D) = 𝓛(g1, g0, π1; D) = 1/4`, so `𝓔(g0, π1) = 1/4 - 1/4 = 0`.
theorem loss_g0_g0_π1 : loss (1 / 2) D g0 g0 π1 = 1 / 4 := by norm_num [π1, loss_D, g0]
theorem loss_g1_g0_π1 : loss (1 / 2) D g1 g0 π1 = 1 / 4 := by norm_num [π1, loss_D, g0, g1]

theorem bellmanError_g0_π1 : bellmanError (1 / 2) D G G_nonempty g0 π1 = 0 := by
  norm_num [bellmanError, inf'_G, loss_g0_g0_π1, loss_g1_g0_π1]

-- So the version space of `π1` is not empty.
theorem g0_mem_versionSpace_G_π1 : g0 ∈ versionSpace (1 / 2) D G G_nonempty (1 / 2) π1 := by
  rw [mem_versionSpace, bellmanError_g0_π1]
  exact ⟨mem_G.2 (Or.inl rfl), by norm_num⟩

-- So no policy is an output: the rule does not skip the policy whose version space is empty.
example : ¬ ∃ πhat fmin fmax,
    IsBellmanConsistentPessimism (1 / 2) 0 pols G G_nonempty D (1 / 2) πhat fmin fmax := by
  rw [exists_isBellmanConsistentPessimism_iff]
  rintro ⟨-, hV⟩
  have h0 := hV π0 (mem_pols.2 (Or.inl rfl))
  rw [versionSpace_G_π0] at h0
  exact Finset.not_nonempty_empty h0

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.BellmanConsistentPessimismTest
