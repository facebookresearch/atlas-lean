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

`logoToy` is a Plan 7 profile HMM with `L = 2` columns over `Bool`, and `samToy` a SAM-type one
that also has `D 1 → I 1` and `I 1 → D 2` transitions; both satisfy `IsStochastic`
(non-vacuity). For `logoToy` the walks through `M 1, M 2`, `M 1, D 2`, `D 1, M 2`, `D 1, D 2` and
`M 1, I 1, …, I 1, M 2` have probabilities `0.72`, `0.09`, `0.07`, `0.03` and, summed over the
length of the insert run, `0.09`, which add up to `1`. The checks: walk probabilities and visits
of explicit walks, a walk that stops before the last node, and the values that `hit_contrib`
gives: `h(M 1) = 0.9`, `h(D 1) = 0.1`, `h(I 1) = 0.09`, `h(M 2) = 0.88`, `h(D 2) = 0.12`,
`c(I 1) = 0.15`, a run of `n + 1` letters in `I 1` with probability `0.09 · 0.6 · 0.4 ^ n`,
expected length `1.93`, and a forward pass of time `22`. Its HMM logo against the uniform
background has the stacks `M 1, I 1, M 2`, of widths `0.9, 0.15, 0.88` (summing to the expected
length) and darker parts `0.9, 0.09, 0.88`; the insert stack, whose emissions are the background,
has height `0`, and the stack of `M 1` has height `(0.9 log 1.8 + 0.1 log 0.2) / log 2`. For
`samToy`, `h(I 1) = 0.1` and `h(M 2) = 259 / 300`, with the factor `μ = 5 / 6`.
-/

namespace Cslib.Bioinformatics.HMM.HMMLogoTest

open ProfileHMM

/-- The toy profile's transitions out of the begin state and node `1`; all others are `0`. -/
noncomputable def logoToyTrans : ℕ → ProfileState → ProfileState → ℝ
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
noncomputable def logoToy : ProfileHMM 2 Bool ℝ where
  trans := logoToyTrans
  stop _ := 1
  emitM k a := if k = 1 then (if a then 9 / 10 else 1 / 10) else (if a then 2 / 10 else 8 / 10)
  emitI _ _ := 1 / 2

/-- The toy profile satisfies Plan 7's restrictions. -/
theorem logoToy_isPlan7 : logoToy.IsPlan7 where
  no_DI k := by rcases k with _ | _ | k <;> rfl
  no_ID k := by rcases k with _ | _ | k <;> rfl
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl

/-- **Non-vacuity**: the toy profile has transition probabilities. -/
theorem logoToy_isStochastic : logoToy.IsStochastic where
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl
  nonneg k hk s t _ := by
    interval_cases k <;> cases s <;> cases t <;> norm_num [logoToy, logoToyTrans]
  sum_eq_one k hk s h0 := by
    interval_cases k
    · obtain rfl := h0 rfl
      norm_num [logoToy, logoToyTrans]
    · cases s <;> norm_num [logoToy, logoToyTrans]
  stop_eq_one _ _ _ := rfl
  self_lt_one k hk0 hk := by
    interval_cases k
    norm_num [logoToy, logoToyTrans]

example : logoToy.walkProb [.M, .M] = 72 / 100 := by
  norm_num [walkProb, walkFrom, next, logoToy, logoToyTrans]

example : logoToy.walkProb [.M, .I, .I, .M] = 9 / 10 * (1 / 10) * (4 / 10) * (6 / 10) := by
  norm_num [walkProb, walkFrom, next, logoToy, logoToyTrans]

/-- A walk that ends before the last node has probability `0`. -/
example : logoToy.walkProb [.M] = 0 := by
  norm_num [walkProb, walkFrom, next]

example : visitsFrom (.M, 0) [.M, .I, .I, .M] = [(.M, 1), (.I, 1), (.I, 1), (.M, 2)] := by
  decide

example : letters .I 1 [.M, .I, .I, .M] = 2 ∧ letters .D 2 [.M, .D] = 0 := by
  decide

/-- The hitting probabilities, expected contributions and expected length of `logoToy`. -/
theorem logoToy_values :
    logoToy.hit .M 1 = 9 / 10 ∧ logoToy.hit .D 1 = 1 / 10 ∧ logoToy.hit .I 1 = 9 / 100 ∧
      logoToy.hit .M 2 = 88 / 100 ∧ logoToy.hit .D 2 = 12 / 100 ∧
      logoToy.contrib .I 1 = 15 / 100 ∧ logoToy.expectedLength = 193 / 100 ∧
      logoToy.hitPass.time = 22 := by
  obtain ⟨-, -, hD, hM1, -, hP, ⟨-, htime⟩, -, hcI, hlen, -, -⟩ :=
    hit_contrib logoToy logoToy_isStochastic (fun _ => 1 / 2)
  have h1 : logoToy.hit .M 1 = 9 / 10 := by rw [hM1 (by norm_num)]; rfl
  have h2 : logoToy.hit .D 1 = 1 / 10 := by rw [hD 1 le_rfl (by norm_num), h1]; norm_num
  obtain ⟨hI1, hM2⟩ := hP logoToy_isPlan7 1 le_rfl (by norm_num)
  have h3 : logoToy.hit .I 1 = 9 / 100 := by
    rw [hI1, h1]; norm_num [logoToy, logoToyTrans]
  have h4 : logoToy.hit .M 2 = 88 / 100 := by
    rw [hM2, h1, h2, h3]; norm_num [logoToy, logoToyTrans]
  have h5 : logoToy.hit .D 2 = 12 / 100 := by rw [hD 2 (by norm_num) le_rfl, h4]; norm_num
  have h6 : logoToy.contrib .I 1 = 15 / 100 := by
    rw [(hcI 1 le_rfl (by norm_num)).2.1, h3]; norm_num [logoToy, logoToyTrans]
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, by rw [htime]⟩
  rw [hlen]
  simp only [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 1 (2 - 1) = {1} by decide,
    Finset.sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), Finset.sum_singleton, h1, h4,
    h3]
  norm_num [logoToy, logoToyTrans]

/-- The run in `I 1` has length `n + 1` with probability `0.09 · 0.6 · 0.4 ^ n`. -/
example (n : ℕ) :
    ∑' w, (if letters .I 1 w = n + 1 then logoToy.walkProb w else 0) =
      9 / 100 * (6 / 10) * (4 / 10) ^ n := by
  obtain ⟨-, -, -, -, -, -, -, -, hcI, -⟩ :=
    hit_contrib logoToy logoToy_isStochastic (fun _ => 1 / 2)
  rw [(hcI 1 le_rfl (by norm_num)).1 n, logoToy_values.2.2.1]
  norm_num [logoToy, logoToyTrans]

/-! ### The HMM logo of `logoToy` against the uniform background -/

/-- The logo's stacks are those of `M 1`, `I 1` and `M 2`. -/
theorem logoToy_logo (π : Bool → ℝ) :
    logoToy.logo π = [logoToy.logoStack π .M 1, logoToy.logoStack π .I 1,
      logoToy.logoStack π .M 2] := by
  simp [logo, List.range'_succ]

/-- The stack widths are `0.9, 0.15, 0.88`, summing to the expected length `1.93`, and the
darker parts are `0.9, 0.09, 0.88`, each within its stack. -/
example :
    (logoToy.logo fun _ => 1 / 2).map LogoStack.width = [9 / 10, 15 / 100, 88 / 100] ∧
      (logoToy.logo fun _ => 1 / 2).map LogoStack.hitWidth = [9 / 10, 9 / 100, 88 / 100] ∧
      ((logoToy.logo fun _ => 1 / 2).map LogoStack.width).sum = 193 / 100 ∧
      ∀ st ∈ logoToy.logo fun _ => 1 / 2, st.hitWidth ≤ st.width := by
  obtain ⟨-, -, -, -, -, -, -, hcM, hcI, -, hwidth, hshade⟩ :=
    hit_contrib logoToy logoToy_isStochastic (fun _ => 1 / 2)
  obtain ⟨h1, -, h3, h4, -, h6, hlen, -⟩ := logoToy_values
  have hM1 : logoToy.contrib .M 1 = 9 / 10 := by rw [hcM 1 le_rfl (by norm_num), h1]
  have hM2 : logoToy.contrib .M 2 = 88 / 100 := by rw [hcM 2 (by norm_num) le_rfl, h4]
  refine ⟨?_, ?_, by rw [hwidth, hlen], hshade⟩
  · simp only [logoToy_logo, List.map_cons, List.map_nil, logoStack, hM1, h6, hM2]
  · simp only [logoToy_logo, List.map_cons, List.map_nil, logoStack, h1, h3, h4]

/-- The insert stack's emissions are the uniform background, so it has height `0`, and so have
its letters. -/
example : (logoToy.logoStack (fun _ => 1 / 2) .I 1).height = 0 ∧
    ∀ a, (logoToy.logoStack (fun _ => 1 / 2) .I 1).letterHeight a = 0 := by
  simp [logoStack, logoToy, Motifs.PWM.infoContent]

/-- The stack of `M 1` has height `(0.9 log 1.8 + 0.1 log 0.2) / log 2`, the information content
of its emissions `(0.9, 0.1)` against the uniform background, and its letter `true` has `0.9`
of that height. -/
example : (logoToy.logoStack (fun _ => 1 / 2) .M 1).height =
      (9 / 10 * Real.log (9 / 5) + 1 / 10 * Real.log (1 / 5)) / Real.log 2 ∧
    (logoToy.logoStack (fun _ => 1 / 2) .M 1).letterHeight true =
      9 / 10 * ((9 / 10 * Real.log (9 / 5) + 1 / 10 * Real.log (1 / 5)) / Real.log 2) := by
  have hsum : ∑ b : Bool, (if b then (9 / 10 : ℝ) else 1 / 10) *
      Real.log ((if b then (9 / 10 : ℝ) else 1 / 10) / (1 / 2)) =
      9 / 10 * Real.log (9 / 5) + 1 / 10 * Real.log (1 / 5) := by
    rw [Fintype.sum_bool]
    norm_num
  simp only [logoStack, logoToy, Motifs.PWM.infoContent, reduceCtorEq, ↓reduceIte, hsum,
    and_self]

/-- A SAM-type profile's transitions: `logoToyTrans` with `D 1 → I 1` and `I 1 → D 2` added,
each of weight `1/10`, and with `D 1 → M 2` lowered from `7/10` to `6/10` and `I 1 → M 2` from
`6/10` to `5/10`, so that the rows out of `D 1` and `I 1` still sum to `1`. -/
noncomputable def samToyTrans : ℕ → ProfileState → ProfileState → ℝ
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
noncomputable def samToy : ProfileHMM 2 Bool ℝ where
  trans := samToyTrans
  stop _ := 1
  emitM _ _ := 1 / 2
  emitI _ _ := 1 / 2

/-- **Non-vacuity** beyond Plan 7: the SAM-type profile has transition probabilities. -/
theorem samToy_isStochastic : samToy.IsStochastic where
  no_I₀ s := by cases s <;> rfl
  no_I_last s := by cases s <;> rfl
  nonneg k hk s t _ := by
    interval_cases k <;> cases s <;> cases t <;> norm_num [samToy, samToyTrans]
  sum_eq_one k hk s h0 := by
    interval_cases k
    · obtain rfl := h0 rfl
      norm_num [samToy, samToyTrans]
    · cases s <;> norm_num [samToy, samToyTrans]
  stop_eq_one _ _ _ := rfl
  self_lt_one k hk0 hk := by
    interval_cases k
    norm_num [samToy, samToyTrans]

/-- `samToy` is not Plan 7: it has a `D → I` transition. -/
example : ¬ samToy.IsPlan7 := fun hp => by
  have := hp.no_DI 1
  norm_num [samToy, samToyTrans] at this

/-- The SAM-type recursion: `h(I 1) = 0.9 · 0.1 + 0.1 · 0.1` and
`h(M 2) = 0.9 · 0.8 + 0.1 · 0.6 + 0.1 · (0.5 / 0.6)`. -/
example : samToy.hit .I 1 = 1 / 10 ∧ samToy.hit .M 2 = 259 / 300 := by
  obtain ⟨-, -, hD, hM1, hrec, -⟩ := hit_contrib samToy samToy_isStochastic (fun _ => 1 / 2)
  have h1 : samToy.hit .M 1 = 9 / 10 := by rw [hM1 (by norm_num)]; rfl
  have h2 : samToy.hit .D 1 = 1 / 10 := by rw [hD 1 le_rfl (by norm_num), h1]; norm_num
  obtain ⟨hI1, hM2⟩ := hrec 1 le_rfl (by norm_num)
  have h3 : samToy.hit .I 1 = 1 / 10 := by
    rw [hI1, h1, h2]; norm_num [samToy, samToyTrans]
  refine ⟨h3, ?_⟩
  rw [hM2, h1, h2, h3]
  norm_num [samToy, samToyTrans]

end Cslib.Bioinformatics.HMM.HMMLogoTest
