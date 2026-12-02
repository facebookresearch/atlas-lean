/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.HMMLogo

/-!
# HMM logo tests

`toy` is a Plan 7 profile HMM with `L = 2` columns over `Bool`, and `toySAM` a SAM-type one that
also has `D 1 → I 1` and `I 1 → D 2` transitions; both satisfy `IsStochastic` (non-vacuity). For
`toy` the walks through `M 1, M 2`, `M 1, D 2`, `D 1, M 2`, `D 1, D 2` and `M 1, I 1, …, I 1, M 2`
have probabilities `0.72`, `0.09`, `0.07`, `0.03` and, summed over the length of the insert run,
`0.09`, which add up to `1`. The checks: walk probabilities and visits of explicit walks, a walk
that stops before the last node, and the values that `hit_contrib` gives:
`h(M 1) = 0.9`, `h(D 1) = 0.1`, `h(I 1) = 0.09`, `h(M 2) = 0.88`, `h(D 2) = 0.12`,
`c(I 1) = 0.15`, a run of `n + 1` letters in `I 1` with probability `0.09 · 0.6 · 0.4 ^ n`,
expected length `1.93`, and a forward pass of time `22`. For `toySAM`,
`h(I 1) = 0.1` and `h(M 2) = 259 / 300`, with the factor `μ = 5 / 6`.
-/

namespace Cslib.Bioinformatics.HMM

open ProfileHMM

/-- The toy profile's transitions out of the begin state and node `1`; all others are `0`. -/
noncomputable def toyTrans : ℕ → ProfileState → ProfileState → ℝ
  | 0, .M, .M => 9 / 10
  | 0, .M, .D => 1 / 10
  | 1, .M, .M => 8 / 10
  | 1, .M, .I => 1 / 10
  | 1, .M, .D => 1 / 10
  | 1, .I, .M => 6 / 10
  | 1, .I, .I => 4 / 10
  | 1, .D, .M => 7 / 10
  | 1, .D, .D => 3 / 10
  | _, _, _ => 0

/-- A Plan 7 profile HMM with two columns over `Bool`. -/
noncomputable def toy : ProfileHMM 2 Bool ℝ where
  trans := toyTrans
  stop _ := 1
  emitM k a := if k = 1 then (if a then 9 / 10 else 1 / 10) else (if a then 2 / 10 else 8 / 10)
  emitI _ _ := 1 / 2

/-- The toy profile satisfies Plan 7's restrictions. -/
theorem toy_isPlan7 : toy.IsPlan7 where
  no_DI k := by rcases k with _ | _ | k <;> rfl
  no_ID k := by rcases k with _ | _ | k <;> rfl
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl

/-- **Non-vacuity**: the toy profile has transition probabilities. -/
theorem toy_isStochastic : toy.IsStochastic where
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl
  nonneg k hk s t _ := by
    interval_cases k <;> cases s <;> cases t <;> norm_num [toy, toyTrans]
  sum_eq_one k hk s h0 := by
    interval_cases k
    · obtain rfl := h0 rfl
      norm_num [toy, toyTrans]
    · cases s <;> norm_num [toy, toyTrans]
  stop_eq_one _ _ _ := rfl
  self_lt_one k hk0 hk := by
    interval_cases k
    norm_num [toy, toyTrans]

example : toy.walkProb [.M, .M] = 72 / 100 := by
  norm_num [walkProb, walkFrom, next, toy, toyTrans]

example : toy.walkProb [.M, .I, .I, .M] = 9 / 10 * (1 / 10) * (4 / 10) * (6 / 10) := by
  norm_num [walkProb, walkFrom, next, toy, toyTrans]

/-- A walk that ends before the last node has probability `0`. -/
example : toy.walkProb [.M] = 0 := by
  norm_num [walkProb, walkFrom, next]

example : visitsFrom (.M, 0) [.M, .I, .I, .M] = [(.M, 1), (.I, 1), (.I, 1), (.M, 2)] := by
  decide

example : letters .I 1 [.M, .I, .I, .M] = 2 ∧ letters .D 2 [.M, .D] = 0 := by
  decide

/-- The hitting probabilities, expected contributions and expected length of `toy`. -/
theorem toy_values :
    toy.hit .M 1 = 9 / 10 ∧ toy.hit .D 1 = 1 / 10 ∧ toy.hit .I 1 = 9 / 100 ∧
      toy.hit .M 2 = 88 / 100 ∧ toy.hit .D 2 = 12 / 100 ∧ toy.contrib .I 1 = 15 / 100 ∧
      toy.expectedLength = 193 / 100 ∧ toy.hitPass.time = 22 := by
  obtain ⟨-, -, hD, hM1, -, hP, ⟨-, htime⟩, hcM, hcI, hlen, -, -⟩ :=
    hit_contrib toy toy_isStochastic (fun _ => 1 / 2)
  have h1 : toy.hit .M 1 = 9 / 10 := by rw [hM1 (by norm_num)]; rfl
  have h2 : toy.hit .D 1 = 1 / 10 := by rw [hD 1 le_rfl (by norm_num), h1]; norm_num
  obtain ⟨hI1, hM2⟩ := hP toy_isPlan7 1 le_rfl (by norm_num)
  have h3 : toy.hit .I 1 = 9 / 100 := by
    rw [hI1, h1]; norm_num [toy, toyTrans]
  have h4 : toy.hit .M 2 = 88 / 100 := by
    rw [hM2, h1, h2, h3]; norm_num [toy, toyTrans]
  have h5 : toy.hit .D 2 = 12 / 100 := by rw [hD 2 (by norm_num) le_rfl, h4]; norm_num
  have h6 : toy.contrib .I 1 = 15 / 100 := by
    rw [(hcI 1 le_rfl (by norm_num)).2.1, h3]; norm_num [toy, toyTrans]
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, by rw [htime]⟩
  rw [hlen]
  simp only [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 (2 - 1) = {1} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton, h1, h4, h3]
  norm_num [toy, toyTrans]

/-- The run in `I 1` has length `n + 1` with probability `0.09 · 0.6 · 0.4 ^ n`. -/
example (n : ℕ) :
    ∑' w, (if letters .I 1 w = n + 1 then toy.walkProb w else 0) =
      9 / 100 * (6 / 10) * (4 / 10) ^ n := by
  obtain ⟨-, -, -, -, -, -, -, -, hcI, -⟩ := hit_contrib toy toy_isStochastic (fun _ => 1 / 2)
  rw [(hcI 1 le_rfl (by norm_num)).1 n, toy_values.2.2.1]
  norm_num [toy, toyTrans]

/-- A SAM-type profile's transitions: `toyTrans` with `D 1 → I 1` and `I 1 → D 2` added. -/
noncomputable def toySAMTrans : ℕ → ProfileState → ProfileState → ℝ
  | 0, .M, .M => 9 / 10
  | 0, .M, .D => 1 / 10
  | 1, .M, .M => 8 / 10
  | 1, .M, .I => 1 / 10
  | 1, .M, .D => 1 / 10
  | 1, .I, .M => 5 / 10
  | 1, .I, .I => 4 / 10
  | 1, .I, .D => 1 / 10
  | 1, .D, .M => 6 / 10
  | 1, .D, .I => 1 / 10
  | 1, .D, .D => 3 / 10
  | _, _, _ => 0

/-- A SAM-type profile HMM with two columns over `Bool`. -/
noncomputable def toySAM : ProfileHMM 2 Bool ℝ where
  trans := toySAMTrans
  stop _ := 1
  emitM _ _ := 1 / 2
  emitI _ _ := 1 / 2

/-- **Non-vacuity** beyond Plan 7: the SAM-type profile has transition probabilities. -/
theorem toySAM_isStochastic : toySAM.IsStochastic where
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl
  nonneg k hk s t _ := by
    interval_cases k <;> cases s <;> cases t <;> norm_num [toySAM, toySAMTrans]
  sum_eq_one k hk s h0 := by
    interval_cases k
    · obtain rfl := h0 rfl
      norm_num [toySAM, toySAMTrans]
    · cases s <;> norm_num [toySAM, toySAMTrans]
  stop_eq_one _ _ _ := rfl
  self_lt_one k hk0 hk := by
    interval_cases k
    norm_num [toySAM, toySAMTrans]

/-- `toySAM` is not Plan 7: it has a `D → I` transition. -/
example : ¬ toySAM.IsPlan7 := fun hp => by
  have := hp.no_DI 1
  norm_num [toySAM, toySAMTrans] at this

/-- The SAM-type recursion: `h(I 1) = 0.9 · 0.1 + 0.1 · 0.1` and
`h(M 2) = 0.9 · 0.8 + 0.1 · 0.6 + 0.1 · (0.5 / 0.6)`. -/
example : toySAM.hit .I 1 = 1 / 10 ∧ toySAM.hit .M 2 = 259 / 300 := by
  obtain ⟨-, -, hD, hM1, hrec, -⟩ := hit_contrib toySAM toySAM_isStochastic (fun _ => 1 / 2)
  have h1 : toySAM.hit .M 1 = 9 / 10 := by rw [hM1 (by norm_num)]; rfl
  have h2 : toySAM.hit .D 1 = 1 / 10 := by rw [hD 1 le_rfl (by norm_num), h1]; norm_num
  obtain ⟨hI1, hM2⟩ := hrec 1 le_rfl (by norm_num)
  have h3 : toySAM.hit .I 1 = 1 / 10 := by
    rw [hI1, h1, h2]; norm_num [toySAM, toySAMTrans]
  refine ⟨h3, ?_⟩
  rw [hM2, h1, h2, h3]
  norm_num [toySAM, toySAMTrans]

end Cslib.Bioinformatics.HMM
