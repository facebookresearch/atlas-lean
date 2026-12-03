/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CorrelationInequalities.Russo
public import MathlibExt.Probability.Distributions.PoissonGamma
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import MathlibExt.Probability.Configuration.CylinderDeriv
import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Reinfection counts under a fixed immunity interval

The discrete hardcore Poisson model of Cherednik: an epidemic cycle lasts `N` days, each day
brings an exposure or not, and an exposure on day `x` is an infection unless the individual is
immune on day `x`; an infection on day `x` makes the individual immune on days
`x + 1, …, x + L`, and exposures on those days are ignored. With independent exposures of
probability `β` on each day this is a discrete, time-ordered Matérn type II process on
`{1, …, N}`.

## Main definitions

* `infections L ω`: the number of infections for the exposure pattern `ω : Fin N → Bool` of the
  days `1, …, N` (`ω i` is `true` when day `i + 1` brings an exposure).
* `infectionWeight N L β r`: the weight `StatMech.prob β` of the patterns with exactly `r`
  infections, the sum over them of `∏ i, (if ω i then β else 1 - β)`, for any real `β`.
* `hardcoreTerm L β r N`: for integers `r` and `N`,
  `P(r, N, β) = C(N - L r, r) β^r (1 - β)^(N - L r - r)`, set to `0` when `r < 0` or
  `N < (L + 1) r`.

## Main result

* `infectionCount_distribution`. For `β : ℝ≥0` with `β ≤ 1`, `infectionWeight N L β r` is the
  probability of exactly `r` infections under `StatMech.bernoulliProductMeasure β`. For
  `0 ≤ β ≤ 1` it equals `P(r, N, β) + β ∑_{i=1}^{L} P(r - 1, N - i, β)`, and, when `0 < r` and
  `L r < N`, `C(N - L r, r) β^r (1 - β)^(N - L r - r) + β^r / (r - 1)! · F_r(1 - β)` with `F_r` the
  `(r - 1)`th derivative of `X ↦ X^(N - L r) (1 - X^L) / (1 - X)` (read with `x / 0 = 0`, and with
  the exponent truncated at `0`); for `0 ≤ β ≤ 1` these weights sum to `1` over `r` and the weight
  of `r = 0` is `(1 - β)^N`; for `0 < β < 1` the weight of `r` is positive exactly when
  `r ≤ (N + L) / (L + 1)`. For `α > 0`, `0 ≤ ν ≤ 1` and natural numbers `L_N` with
  `L_N / N → ν`, the weights at `L = L_N` and `β = α / N` converge, as `N → ∞`, to the limits
  that item 7 of the theorem gives: differences of Poisson distribution functions
  (`ProbabilityTheory.poissonCDF`), and the Poisson law of mean `α` when `ν = 0`.

## Implementation notes

The patterns are counted day by day, conditioning on the first day: an exposure there is an
infection, followed by `L` days of immunity. For every real `β`, the weight of the patterns of `n`
days with at most `r` infections is the binomial sum `∑_{j ≤ r} C(m, j) β^j (1 - β)^(m - j)`, that
is `1 - ProbabilityTheory.binomTail m (r + 1) β`, with `m = n - L r` truncated at `0`. Differences
of these sums give the weights, Cherednik's formula follows by telescoping, and the continuous
limit from the Poisson limit of each binomial term.

## References

* I. Cherednik, *Discrete Poisson hardcore 1D model and applications*, Contemporary Mathematics
  823, American Mathematical Society (2025), 169–187; preprint arXiv:2202.09176 (v3, 2022),
  Sections 2 and 3.
-/

open Filter Topology Finset ProbabilityTheory

namespace Domains.Biology.Epidemiology.ReinfectionCounts

@[expose] public section

-- The number of infections along a list of daily exposure indicators, read in order, started
-- with `k` days of immunity left: a day of immunity uses up one of them, and on any other day an
-- exposure is an infection, which leaves `L` days of immunity.
def infectionsFrom (L : ℕ) : ℕ → List Bool → ℕ
  | _, [] => 0
  | k + 1, _ :: es => infectionsFrom L k es
  | 0, true :: es => infectionsFrom L L es + 1
  | 0, false :: es => infectionsFrom L 0 es

/-- **Number of infections in the discrete hardcore Poisson model.** For an exposure pattern
`ω : Fin N → Bool` of the days `1, …, N`, where day `i + 1` brings an exposure when `ω i` is
`true`, `infections L ω` is the number of days on which an exposure is an infection: an exposure
on day `x` is an infection unless an infection on some day `y < x` has `x ≤ y + L`. So an infection
on day `x` makes the individual immune on days `x + 1, …, x + L`, and exposures on those days are
ignored.

Source: I. Cherednik, *Discrete Poisson hardcore 1D model and applications*, Contemporary
Mathematics 823 (2025), 169–187; arXiv:2202.09176 (v3), Section 2, "Adding immunity". -/
def infections (L : ℕ) {N : ℕ} (ω : StatMech.ConfigSpace (Fin N)) : ℕ :=
  infectionsFrom L 0 (List.ofFn ω)

/-- **Weight of `r` infections in the discrete hardcore Poisson model.** For a real number `β`,
`infectionWeight N L β r` is the weight `StatMech.prob β` of the set of exposure patterns
`ω : Fin N → Bool` with `infections L ω = r`: the sum, over these patterns, of the product
`∏ i, (if ω i then β else 1 - β)`.

Source: the quantity `π_r` of I. Cherednik, *Discrete Poisson hardcore 1D model and
applications*, Contemporary Mathematics 823 (2025), 169–187; arXiv:2202.09176 (v3), Section 2,
"Adding immunity", where `β` is the probability of an exposure on each day. Its definition as a
weight for every real `β` is original to this formalization. -/
noncomputable def infectionWeight (N L : ℕ) (β : ℝ) (r : ℕ) : ℝ :=
  StatMech.prob β {ω : StatMech.ConfigSpace (Fin N) | infections L ω = r}

-- Cherednik's term `P(r, N, β) = C(N - L r, r) β^r (1 - β)^(N - L r - r)` for integers `r` and
-- `N`, set to `0` when `r < 0` or `N < (L + 1) r` (arXiv:2202.09176, Section 2).
noncomputable def hardcoreTerm (L : ℕ) (β : ℝ) (r N : ℤ) : ℝ :=
  if r < 0 ∨ N < (L + 1) * r then 0
  else ((N - L * r).toNat.choose r.toNat : ℝ) * β ^ r.toNat * (1 - β) ^ (N - L * r - r).toNat

end

/-! ### Binomial probabilities and distribution functions -/

-- `b(n, j) = C(n, j) β^j (1 - β)^(n - j)`, the summand of `ProbabilityTheory.binomTail`, with
-- truncated subtraction in the exponent.
private noncomputable def binPMF (β : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * β ^ j * (1 - β) ^ (n - j)

-- The binomial distribution function `F(n; s) = 1 - P(Bin(n, β) ≥ s + 1)`, through the upper
-- tail `ProbabilityTheory.binomTail`.
private noncomputable def binCDF (β : ℝ) (n s : ℕ) : ℝ :=
  1 - binomTail n (s + 1) β

private lemma binPMF_eq_zero (β : ℝ) {n j : ℕ} (h : n < j) : binPMF β n j = 0 := by
  simp [binPMF, Nat.choose_eq_zero_of_lt h]

private lemma binPMF_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (n j : ℕ) : 0 ≤ binPMF β n j := by
  unfold binPMF
  have : 0 ≤ 1 - β := by linarith
  positivity

private lemma binPMF_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {n j : ℕ} (h : j ≤ n) :
    0 < binPMF β n j := by
  unfold binPMF
  have : 0 < 1 - β := by linarith
  have := Nat.choose_pos h
  positivity

private lemma binPMF_succ_succ (β : ℝ) (n j : ℕ) :
    binPMF β (n + 1) (j + 1) = (1 - β) * binPMF β n (j + 1) + β * binPMF β n j := by
  unfold binPMF
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
  rcases lt_or_ge n (j + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    push_cast
    ring
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
    rw [show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega]
    push_cast
    ring

private lemma binCDF_eq_one (β : ℝ) {n s : ℕ} (h : n ≤ s) : binCDF β n s = 1 := by
  rw [binCDF, binomTail_of_lt (by omega), sub_zero]

private lemma binCDF_zero_left (β : ℝ) (s : ℕ) : binCDF β 0 s = 1 :=
  binCDF_eq_one β (Nat.zero_le s)

private lemma binCDF_succ_left (β : ℝ) (n s : ℕ) :
    binCDF β (n + 1) s = binCDF β n s - β * binPMF β n s := by
  rw [binCDF, binCDF, binomTail_succ_trials, binPMF]
  ring

private lemma binCDF_zero_right (β : ℝ) (n : ℕ) : binCDF β n 0 = (1 - β) ^ n := by
  induction n with
  | zero => exact binCDF_zero_left β 0
  | succ n ih =>
    rw [binCDF_succ_left, ih]
    simp only [binPMF, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      pow_succ]
    ring

private lemma binCDF_succ_right (β : ℝ) (n s : ℕ) :
    binCDF β n (s + 1) = binCDF β n s + binPMF β n (s + 1) := by
  induction n with
  | zero =>
    rw [binCDF_zero_left, binCDF_zero_left, binPMF_eq_zero β (Nat.succ_pos s), add_zero]
  | succ n ih =>
    rw [binCDF_succ_left, binCDF_succ_left, ih, binPMF_succ_succ]
    ring

private lemma binCDF_succ_succ (β : ℝ) (n s : ℕ) :
    binCDF β (n + 1) (s + 1) = (1 - β) * binCDF β n (s + 1) + β * binCDF β n s := by
  rw [binCDF_succ_left, binCDF_succ_right]
  ring

private lemma binCDF_eq_sum (β : ℝ) (n s : ℕ) :
    binCDF β n s = ∑ j ∈ range (s + 1), binPMF β n j := by
  induction s with
  | zero => simp [binCDF_zero_right, binPMF]
  | succ s ih => rw [binCDF_succ_right, ih, sum_range_succ _ (s + 1)]

private lemma binCDF_sub_binCDF (β : ℝ) (s : ℕ) {a c : ℕ} (h : a ≤ c) :
    binCDF β a s - binCDF β c s = ∑ t ∈ Ico a c, β * binPMF β t s := by
  induction c, h using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    rw [sum_Ico_succ_top hac, ← ih, binCDF_succ_left]
    ring

/-! ### The day-by-day recursion -/

-- The weight of the exposure patterns of `n` days with at most `r` infections, started with
-- `k` days of immunity left.
private noncomputable def cumWeight (L : ℕ) (β : ℝ) (k n r : ℕ) : ℝ :=
  ∑ ω : Fin n → Bool,
    if infectionsFrom L k (List.ofFn ω) ≤ r then StatMech.configWeight β ω else 0

private lemma sum_fin_succ_bool {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ ω, f ω = ∑ ω : Fin n → Bool, (f (Fin.cons true ω) + f (Fin.cons false ω)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

private lemma configWeight_cons (β : ℝ) {n : ℕ} (b : Bool) (ω : Fin n → Bool) :
    StatMech.configWeight β (Fin.cons b ω : Fin (n + 1) → Bool) =
      (if b then β else 1 - β) * StatMech.configWeight β ω := by
  simp [StatMech.configWeight, StatMech.edgeWeight, Fin.prod_univ_succ]

private lemma cumWeight_zero (L : ℕ) (β : ℝ) (k r : ℕ) : cumWeight L β k 0 r = 1 := by
  simp [cumWeight, infectionsFrom, StatMech.configWeight]

private lemma cumWeight_succ_succ (L : ℕ) (β : ℝ) (k n r : ℕ) :
    cumWeight L β (k + 1) (n + 1) r = cumWeight L β k n r := by
  unfold cumWeight
  rw [sum_fin_succ_bool]
  refine sum_congr rfl fun ω _ => ?_
  simp only [List.ofFn_cons, infectionsFrom, configWeight_cons, ite_true, Bool.false_eq_true,
    ite_false]
  split_ifs <;> ring

private lemma cumWeight_zero_succ_zero (L : ℕ) (β : ℝ) (n : ℕ) :
    cumWeight L β 0 (n + 1) 0 = (1 - β) * cumWeight L β 0 n 0 := by
  unfold cumWeight
  rw [sum_fin_succ_bool, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  simp only [List.ofFn_cons, infectionsFrom, configWeight_cons, ite_true, Bool.false_eq_true,
    ite_false, Nat.add_one_le_iff, Nat.not_lt_zero]
  split_ifs <;> ring

private lemma cumWeight_zero_succ_succ (L : ℕ) (β : ℝ) (n s : ℕ) :
    cumWeight L β 0 (n + 1) (s + 1) =
      (1 - β) * cumWeight L β 0 n (s + 1) + β * cumWeight L β L n s := by
  unfold cumWeight
  rw [sum_fin_succ_bool, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  simp only [List.ofFn_cons, infectionsFrom, configWeight_cons, ite_true, Bool.false_eq_true,
    ite_false, Nat.add_le_add_iff_right]
  split_ifs <;> ring

private lemma cumWeight_of_le (L : ℕ) (β : ℝ) {k n : ℕ} (h : k ≤ n) (r : ℕ) :
    cumWeight L β k n r = cumWeight L β 0 (n - k) r := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [cumWeight_succ_succ, ih (by omega), Nat.add_sub_add_right]

private lemma cumWeight_of_ge (L : ℕ) (β : ℝ) {k n : ℕ} (h : n ≤ k) (r : ℕ) :
    cumWeight L β k n r = 1 := by
  induction n generalizing k with
  | zero => exact cumWeight_zero L β k r
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [cumWeight_succ_succ, ih (by omega)]

-- At most `r` infections in `n` days have the weight of at most `r` successes in `n - L r`
-- Bernoulli trials.
private lemma cumWeight_eq_binCDF (L : ℕ) (β : ℝ) (n r : ℕ) :
    cumWeight L β 0 n r = binCDF β (n - L * r) r := by
  induction n using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    rcases n with _ | m
    · rw [cumWeight_zero, Nat.zero_sub, binCDF_zero_left]
    · rcases r with _ | s
      · rw [cumWeight_zero_succ_zero, ih m (by omega), mul_zero, Nat.sub_zero, Nat.sub_zero,
          binCDF_zero_right, binCDF_zero_right, pow_succ]
        ring
      · rw [cumWeight_zero_succ_succ, ih m (by omega), mul_add_one]
        by_cases hm : L * s + L ≤ m
        · rw [cumWeight_of_le L β (by omega), ih (m - L) (by omega),
            show m + 1 - (L * s + L) = m - (L * s + L) + 1 by omega,
            show m - L - L * s = m - (L * s + L) by omega, binCDF_succ_succ]
        · rw [show m + 1 - (L * s + L) = 0 by omega, show m - (L * s + L) = 0 by omega,
            binCDF_zero_left]
          by_cases hL : L ≤ m
          · rw [cumWeight_of_le L β hL, ih (m - L) (by omega), show m - L - L * s = 0 by omega,
              binCDF_zero_left]
            ring
          · rw [cumWeight_of_ge L β (by omega)]
            ring

/-! ### The distribution of the number of infections -/

private lemma infectionWeight_eq_sum (N L : ℕ) (β : ℝ) (r : ℕ) :
    infectionWeight N L β r = ∑ ω : Fin N → Bool,
      if infectionsFrom L 0 (List.ofFn ω) = r then StatMech.configWeight β ω else 0 := by
  unfold infectionWeight StatMech.prob
  refine sum_congr rfl fun ω _ => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, infections]
  split_ifs <;> ring

private lemma infectionWeight_zero_eq (N L : ℕ) (β : ℝ) :
    infectionWeight N L β 0 = (1 - β) ^ N := by
  have h := cumWeight_eq_binCDF L β N 0
  rw [mul_zero, Nat.sub_zero, binCDF_zero_right] at h
  rw [← h, infectionWeight_eq_sum]
  unfold cumWeight
  simp only [Nat.le_zero]

private lemma infectionWeight_succ_eq (N L : ℕ) (β : ℝ) (s : ℕ) :
    infectionWeight N L β (s + 1) =
      binCDF β (N - L * (s + 1)) (s + 1) - binCDF β (N - L * s) s := by
  rw [← cumWeight_eq_binCDF, ← cumWeight_eq_binCDF, infectionWeight_eq_sum]
  unfold cumWeight
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

private lemma infectionWeight_succ_expand (N L : ℕ) (β : ℝ) (s : ℕ) :
    infectionWeight N L β (s + 1) = binPMF β (N - L * (s + 1)) (s + 1) +
      ∑ t ∈ Ico (N - L * (s + 1)) (N - L * s), β * binPMF β t s := by
  rw [infectionWeight_succ_eq, binCDF_succ_right,
    ← binCDF_sub_binCDF β s (Nat.sub_le_sub_left (Nat.mul_le_mul_left L (Nat.le_succ s)) N)]
  ring

/-! ### The page's form of the distribution -/

private lemma hardcoreTerm_neg (L : ℕ) (β : ℝ) {r : ℤ} (h : r < 0) (N : ℤ) :
    hardcoreTerm L β r N = 0 :=
  ite_eq_left (Or.inl h)

private lemma hardcoreTerm_natCast (L : ℕ) (β : ℝ) (s N : ℕ) :
    hardcoreTerm L β s N = binPMF β (N - L * s) s := by
  unfold hardcoreTerm binPMF
  by_cases h : (N : ℤ) < (L + 1) * s
  · have h' : N < L * s + s := by
      have : N < (L + 1) * s := by exact_mod_cast h
      rwa [add_one_mul] at this
    have hs : 0 < s := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp at h'
      · exact hs
    rw [ite_eq_left (Or.inr h), Nat.choose_eq_zero_of_lt (by omega : N - L * s < s)]
    simp
  · have h' : L * s + s ≤ N := by
      have : (L + 1) * s ≤ N := by exact_mod_cast not_lt.mp h
      rwa [add_one_mul] at this
    rw [ite_eq_right (not_or.mpr ⟨by omega, h⟩), show ((N : ℤ) - L * s).toNat = N - L * s by omega,
      show ((N : ℤ) - L * s - s).toNat = N - L * s - s by omega]
    simp only [Int.toNat_natCast]

private lemma hardcoreTerm_sub (L : ℕ) (β : ℝ) (s N i : ℕ) :
    hardcoreTerm L β s ((N : ℤ) - i) = if i ≤ N then binPMF β (N - i - L * s) s else 0 := by
  split_ifs with h
  · rw [show (N : ℤ) - i = ((N - i : ℕ) : ℤ) by omega, hardcoreTerm_natCast]
  · have : (0 : ℤ) ≤ (L + 1) * s := by positivity
    exact ite_eq_left (Or.inr (by omega))

private lemma page_term (L : ℕ) (β : ℝ) (s N i : ℕ) :
    β * hardcoreTerm L β s ((N : ℤ) - i) =
      if i ≤ N - L * s then β * binPMF β (N - L * s - i) s else 0 := by
  rw [hardcoreTerm_sub]
  by_cases hi : i ≤ N - L * s
  · rw [ite_eq_left (by omega : i ≤ N), ite_eq_left hi, Nat.sub_right_comm]
  · rw [ite_eq_right hi]
    by_cases hN : i ≤ N
    · have hs : 0 < s := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · simp only [mul_zero, Nat.sub_zero] at hi
          omega
        · exact hs
      rw [ite_eq_left hN, show N - i - L * s = 0 by omega, binPMF_eq_zero β hs, mul_zero]
    · rw [ite_eq_right hN, mul_zero]

private lemma sum_Icc_reflect (f : ℕ → ℝ) (c K : ℕ) :
    ∑ i ∈ Icc 1 K, (if i ≤ c then f (c - i) else 0) = ∑ t ∈ Ico (c - K) c, f t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    by_cases h : K + 1 ≤ c
    · rw [ite_eq_left h, sum_eq_sum_Ico_succ_bot (show c - (K + 1) < c by omega) f,
        show c - (K + 1) + 1 = c - K by omega]
      ring
    · rw [ite_eq_right h, add_zero, show c - (K + 1) = c - K by omega]

private lemma infectionWeight_eq_page (N L : ℕ) (β : ℝ) (r : ℕ) :
    infectionWeight N L β r = hardcoreTerm L β r N +
      β * ∑ i ∈ Icc 1 L, hardcoreTerm L β ((r : ℤ) - 1) ((N : ℤ) - i) := by
  rcases r with _ | s
  · rw [infectionWeight_zero_eq, sum_eq_zero fun i _ => hardcoreTerm_neg L β (by norm_num) _,
      mul_zero, add_zero, hardcoreTerm_natCast]
    simp [binPMF]
  · have e : ((s + 1 : ℕ) : ℤ) - 1 = s := by push_cast; ring
    rw [infectionWeight_succ_expand, e, hardcoreTerm_natCast, mul_sum]
    simp only [page_term]
    rw [show (∑ i ∈ Icc 1 L, if i ≤ N - L * s then β * binPMF β (N - L * s - i) s else 0) =
        ∑ t ∈ Ico (N - L * s - L) (N - L * s), β * binPMF β t s from
        sum_Icc_reflect (fun t => β * binPMF β t s) _ _,
      show N - L * s - L = N - L * (s + 1) by rw [mul_add_one, Nat.sub_sub]]

private lemma iteratedDeriv_geom (a L s : ℕ) {x : ℝ} (hx : x ≠ 1) :
    iteratedDeriv s (fun X : ℝ => X ^ a * ((1 - X ^ L) / (1 - X))) x =
      ∑ j ∈ range L, ((a + j).descFactorial s : ℝ) * x ^ (a + j - s) := by
  have heq : (fun X : ℝ => X ^ a * ((1 - X ^ L) / (1 - X))) =ᶠ[𝓝 x]
      fun X => ∑ j ∈ range L, X ^ (a + j) := by
    filter_upwards [eventually_ne_nhds hx] with X hX
    have h1 : (1 : ℝ) - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
    rw [← geom_sum_mul_neg, mul_div_assoc, div_self h1, mul_one, mul_sum]
    simp_rw [pow_add]
  rw [heq.iteratedDeriv_eq, iteratedDeriv_fun_sum fun j _ => by fun_prop]
  simp only [iteratedDeriv_pow]

private lemma infectionWeight_eq_deriv (N L : ℕ) (β : ℝ) (s : ℕ) (h : L * (s + 1) < N) :
    infectionWeight N L β (s + 1) =
      ((N - L * (s + 1)).choose (s + 1) : ℝ) * β ^ (s + 1) *
          (1 - β) ^ (N - L * (s + 1) - (s + 1)) +
        β ^ (s + 1) / (s.factorial : ℝ) *
          iteratedDeriv s (fun X : ℝ => X ^ (N - L * (s + 1)) * ((1 - X ^ L) / (1 - X)))
            (1 - β) := by
  have h' : L * s + L < N := by rwa [mul_add_one] at h
  rw [infectionWeight_succ_expand]
  congr 1
  rw [show N - L * s = (N - L * (s + 1)) + L by rw [mul_add_one]; omega, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  rcases eq_or_ne β 0 with rfl | hβ
  · simp
  · rw [iteratedDeriv_geom _ _ _ (by intro h'; apply hβ; linarith), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    unfold binPMF
    push_cast
    field_simp
    ring

/-! ### Positivity and normalisation -/

private lemma infectionWeight_pos_iff {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (N L r : ℕ) :
    0 < infectionWeight N L β r ↔ (r : ℝ) ≤ ((N : ℝ) + L) / ((L : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  rcases r with _ | s
  · rw [infectionWeight_zero_eq, Nat.cast_zero, zero_mul]
    exact ⟨fun _ => by positivity, fun _ => pow_pos (by linarith) N⟩
  · have key : ((s + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (N : ℝ) + L ↔ L * s + s + 1 ≤ N := by
      rw [show ((s + 1 : ℕ) : ℝ) * ((L : ℝ) + 1) = ((L * s + s + 1 + L : ℕ) : ℝ) by
          push_cast; ring,
        show (N : ℝ) + L = ((N + L : ℕ) : ℝ) by push_cast; ring, Nat.cast_le]
      omega
    rw [key, infectionWeight_succ_expand, mul_add_one]
    constructor
    · intro hpos
      by_contra hlt
      have hA : binPMF β (N - (L * s + L)) (s + 1) = 0 := binPMF_eq_zero β (by omega)
      have hB : ∑ t ∈ Ico (N - (L * s + L)) (N - L * s), β * binPMF β t s = 0 :=
        sum_eq_zero fun t ht => by
          rw [mem_Ico] at ht
          rw [binPMF_eq_zero β (by omega), mul_zero]
      rw [hA, hB, add_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro hc
      by_cases ha : s + 1 ≤ N - (L * s + L)
      · exact add_pos_of_pos_of_nonneg (binPMF_pos h0 h1 ha)
          (sum_nonneg fun t _ => mul_nonneg h0.le (binPMF_nonneg h0.le h1.le t s))
      · refine add_pos_of_nonneg_of_pos (binPMF_nonneg h0.le h1.le _ _) ?_
        exact sum_pos' (fun t _ => mul_nonneg h0.le (binPMF_nonneg h0.le h1.le t s))
          ⟨N - L * s - 1, mem_Ico.mpr ⟨by omega, by omega⟩,
            mul_pos h0 (binPMF_pos h0 h1 (by omega))⟩

private lemma sum_range_infectionWeight (N L : ℕ) (β : ℝ) (R : ℕ) :
    ∑ r ∈ range (R + 1), infectionWeight N L β r = binCDF β (N - L * R) R := by
  induction R with
  | zero => simp [infectionWeight_zero_eq, binCDF_zero_right]
  | succ R ih =>
    rw [sum_range_succ, ih, infectionWeight_succ_eq]
    ring

private lemma infectionWeight_eq_zero_of_lt (N L : ℕ) (β : ℝ) {r : ℕ} (h : N < r) :
    infectionWeight N L β r = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [infectionWeight_succ_eq, binCDF_eq_one β (by omega), binCDF_eq_one β (by omega), sub_self]

private lemma hasSum_infectionWeight (N L : ℕ) (β : ℝ) : HasSum (infectionWeight N L β) 1 := by
  have h : HasSum (infectionWeight N L β) (∑ r ∈ range (N + 1), infectionWeight N L β r) :=
    hasSum_sum_of_ne_finset_zero
      fun r hr => infectionWeight_eq_zero_of_lt N L β (by simp only [mem_range] at hr; omega)
  rwa [sum_range_infectionWeight, binCDF_eq_one β (by omega)] at h

private lemma infectionWeight_eq_real (N L : ℕ) (β : NNReal) (hβ : β ≤ 1) (r : ℕ) :
    infectionWeight N L β r = (StatMech.bernoulliProductMeasure β hβ).real
      {ω : StatMech.ConfigSpace (Fin N) | infections L ω = r} :=
  (StatMech.finiteRealProb_eq_prob β hβ _).symm

/-! ### The continuous limit -/

private lemma tendsto_natSub_div {n : ℕ → ℕ} {c : ℝ}
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 c)) (i : ℕ) :
    Tendsto (fun N : ℕ => ((n N - i : ℕ) : ℝ) / N) atTop (𝓝 c) := by
  have hlow := hn.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hn (fun N => ?_) (fun N => ?_)
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rcases le_total i (n N) with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
      exact_mod_cast h
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (Nat.cast_nonneg N)

private lemma tendsto_binPMF (α : ℝ) {n : ℕ → ℕ} {c : ℝ}
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun N : ℕ => binPMF (α / N) (n N) k) atTop
      (𝓝 (Real.exp (-(α * c)) * (α * c) ^ k / k.factorial)) := by
  have hA : Tendsto (fun N : ℕ => ((n N).choose k : ℝ) * (α / N) ^ k) atTop
      (𝓝 ((α * c) ^ k / k.factorial)) := by
    have hprod : Tendsto (fun N : ℕ => ∏ i ∈ range k, (α * (((n N - i : ℕ) : ℝ) / N))) atTop
        (𝓝 ((α * c) ^ k)) := by
      have := tendsto_finsetProd (range k) fun i _ => (tendsto_natSub_div hn i).const_mul α
      simpa [prod_const, card_range] using this
    refine (hprod.div_const (k.factorial : ℝ)).congr fun N => ?_
    have h1 : ((n N).descFactorial k : ℝ) = (k.factorial : ℝ) * (n N).choose k := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod] at h1
    rw [div_eq_iff (by positivity)]
    have h2 : ∏ i ∈ range k, (α * (((n N - i : ℕ) : ℝ) / N)) =
        (∏ i ∈ range k, ((n N - i : ℕ) : ℝ)) * (α / N) ^ k := by
      rw [show (α / N) ^ k = ∏ _i ∈ range k, (α / N) by rw [prod_const, card_range],
        ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by ring
    rw [h2, h1]
    ring
  have hB : Tendsto (fun N : ℕ => (1 - α / N) ^ (n N - k)) atTop (𝓝 (Real.exp (-(α * c)))) := by
    have hbase : Tendsto (fun N : ℕ => (1 - α / N) ^ N) atTop (𝓝 (Real.exp (-α))) := by
      have := Real.tendsto_one_add_div_pow_exp (-α)
      simp only [neg_div, ← sub_eq_add_neg] at this
      exact this
    have hrpow := hbase.rpow (tendsto_natSub_div hn k) (Or.inl (Real.exp_pos _).ne')
    rw [← Real.exp_mul, neg_mul] at hrpow
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0,
      (tendsto_const_div_atTop_nhds_zero_nat α).eventually (ge_mem_nhds one_pos)] with N hN hα
    have hx : (0 : ℝ) ≤ 1 - α / N := by linarith
    have hN' : (N : ℝ) ≠ 0 := by positivity
    rw [← Real.rpow_natCast (1 - α / N) N, ← Real.rpow_mul hx,
      show (N : ℝ) * (((n N - k : ℕ) : ℝ) / N) = ((n N - k : ℕ) : ℝ) by field_simp,
      Real.rpow_natCast]
  have h := hA.mul hB
  rw [show (α * c) ^ k / k.factorial * Real.exp (-(α * c)) =
    Real.exp (-(α * c)) * (α * c) ^ k / k.factorial by ring] at h
  exact h

private lemma tendsto_binCDF (α : ℝ) {n : ℕ → ℕ} {c : ℝ}
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 c)) (s : ℕ) :
    Tendsto (fun N : ℕ => binCDF (α / N) (n N) s) atTop
      (𝓝 (ProbabilityTheory.poissonCDF (α * c) s)) := by
  simp_rw [binCDF_eq_sum]
  exact tendsto_finsetSum _ fun j _ => tendsto_binPMF α hn j

private lemma tendsto_sub_mul_div {L : ℕ → ℕ} {ν : ℝ}
    (hL : Tendsto (fun N : ℕ => (L N : ℝ) / N) atTop (𝓝 ν)) (s : ℕ) :
    Tendsto (fun N : ℕ => ((N - L N * s : ℕ) : ℝ) / N) atTop (𝓝 (max (1 - s * ν) 0)) := by
  have hlim : Tendsto (fun N : ℕ => max (1 - s * ((L N : ℝ) / N)) 0) atTop
      (𝓝 (max (1 - s * ν) 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hL)).max tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases le_total (L N * s) N with h | h
  · have h' : ((L N : ℝ) * s) ≤ N := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left]
    · push_cast
      field_simp
    · rw [sub_nonneg, mul_div_assoc', div_le_one hN']
      linarith
  · have h' : (N : ℝ) ≤ (L N : ℝ) * s := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_right]
    · simp
    · rw [sub_nonpos, mul_div_assoc', le_div_iff₀ hN']
      linarith

private lemma tendsto_infectionWeight_succ (α : ℝ) {L : ℕ → ℕ} {ν : ℝ}
    (hL : Tendsto (fun N : ℕ => (L N : ℝ) / N) atTop (𝓝 ν)) (s : ℕ) :
    Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) (s + 1)) atTop
      (𝓝 (ProbabilityTheory.poissonCDF (α * max (1 - ((s + 1 : ℕ) : ℝ) * ν) 0) (s + 1) -
        ProbabilityTheory.poissonCDF (α * max (1 - (s : ℝ) * ν) 0) s)) := by
  simp_rw [infectionWeight_succ_eq]
  exact (tendsto_binCDF α (tendsto_sub_mul_div hL (s + 1)) (s + 1)).sub
    (tendsto_binCDF α (tendsto_sub_mul_div hL s) s)

private lemma tendsto_infectionWeight_zero (α : ℝ) (L : ℕ → ℕ) :
    Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) 0) atTop (𝓝 (Real.exp (-α))) := by
  simp_rw [infectionWeight_zero_eq]
  have := Real.tendsto_one_add_div_pow_exp (-α)
  simp only [neg_div, ← sub_eq_add_neg] at this
  exact this

/-! ### The distribution of the number of infections and its continuous limit -/

/-- **Distribution of reinfection counts under a fixed immunity interval.** In the discrete
hardcore Poisson model (`infections`) with `N` days and immunity interval `L`, write
`π_r = infectionWeight N L β r`, and for integers `r` and `N` write
`P(r, N, β) = hardcoreTerm L β r N = C(N - L r, r) β^r (1 - β)^(N - L r - r)`, which is `0` when
`r < 0` or `N < (L + 1) r`. Then, for natural numbers `N`, `L` and `r`:

1. for `β : ℝ≥0` with `β ≤ 1`, `π_r` is the probability of exactly `r` infections when the days
   bring exposures independently with probability `β` (`StatMech.bernoulliProductMeasure`);
2. for `0 ≤ β ≤ 1`, `π_r = P(r, N, β) + β ∑_{i=1}^{L} P(r - 1, N - i, β)`;
3. for `0 ≤ β ≤ 1`, `0 < r` and `L r < N`,
   `π_r = C(N - L r, r) β^r (1 - β)^(N - L r - r) + β^r / (r - 1)! · F_r(1 - β)`, where `F_r` is
   the `(r - 1)`th derivative (`iteratedDeriv`) of the real function
   `X ↦ X^(N - L r) (1 - X^L) / (1 - X)`, read with `x / 0 = 0`, and the exponent
   `N - L r - r` is truncated at `0` (the binomial coefficient is `0` when it would be negative);
4. for `0 < β < 1`, `π_r > 0` if and only if `r ≤ (N + L) / (L + 1)`;
5. for `0 ≤ β ≤ 1`, `∑_r π_r = 1` (`HasSum`);
6. for `0 ≤ β ≤ 1`, `π_0 = (1 - β)^N`, whatever `L` is;
7. let `α > 0`, `0 ≤ ν ≤ 1` and natural numbers `L_N` with `L_N / N → ν` as `N → ∞`, take
   `π_r` at `L = L_N` and `β = α / N`, and write `Π(λ, r) = e^{-λ} ∑_{k=0}^{r} λ^k / k!`
   (`poissonCDF`). Then `π_0 → Π(α, 0)`. If `ν > 0`, then
   `π_r → Π(α (1 - r ν), r) - Π(α (1 - (r - 1) ν), r - 1)` for `1 ≤ r ≤ r♭ = ⌊1 / ν⌋`; if
   moreover `1 / ν ∉ ℤ`, then `π_{r♭ + 1} → 1 - Π(α (1 - r♭ ν), r♭)`; and `π_r → 0` for every
   `r > ⌈1 / ν⌉`. If `ν = 0`, then `π_r → e^{-α} α^r / r!` for every `r`.

In item 7 the limit of `π_0` is the formula for `1 ≤ r ≤ r♭` taken at `r = 0`, where
`Π(λ, -1) = 0` is an empty sum.

Source: I. Cherednik, *Discrete Poisson hardcore 1D model and applications*, Contemporary
Mathematics 823 (2025), 169–187; arXiv:2202.09176 (v3), which takes `L < N` throughout.
Section 2, "Adding immunity": the definition of `π_r` (item 1), formula (3) with its convention
for `P` (item 2), `∑_r π_r = 1` with only `r ≤ (N + L) / (L + 1)` contributing (items 4 and 5),
`π_0 = p_0 = (1 - β)^N` for all `N` and `L` (item 6), and Theorem 2.1, stated there for `L > 0`
(item 3). Section 3: `π_r > 0` for `r ≤ (N + L) / (L + 1)` (item 4); Theorem 3.1 with formula (6),
the formula for `π′_{r♭ + 1}` and the remark on the last nonzero `π_r`, at `r♯` (item 7; the case
`ν = 0` is formula (6) at `ν = 0`, and Section 2 states it for a fixed `L`). The range
`0 < β < 1` in item 4 is original to this formalization, as the source leaves the range of `β`
implicit. -/
public theorem infectionCount_distribution :
    (∀ (N L : ℕ) (β : NNReal) (hβ : β ≤ 1) (r : ℕ),
      infectionWeight N L β r = (StatMech.bernoulliProductMeasure β hβ).real
        {ω : StatMech.ConfigSpace (Fin N) | infections L ω = r}) ∧
    (∀ (N L : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ r : ℕ,
      infectionWeight N L β r = hardcoreTerm L β r N +
        β * ∑ i ∈ Icc 1 L, hardcoreTerm L β ((r : ℤ) - 1) ((N : ℤ) - i)) ∧
    (∀ (N L : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 → ∀ r : ℕ, 0 < r → L * r < N →
      infectionWeight N L β r =
        ((N - L * r).choose r : ℝ) * β ^ r * (1 - β) ^ (N - L * r - r) +
          β ^ r / ((r - 1).factorial : ℝ) *
            iteratedDeriv (r - 1) (fun X : ℝ => X ^ (N - L * r) * ((1 - X ^ L) / (1 - X)))
              (1 - β)) ∧
    (∀ (N L : ℕ) (β : ℝ), 0 < β → β < 1 → ∀ r : ℕ,
      0 < infectionWeight N L β r ↔ (r : ℝ) ≤ ((N : ℝ) + L) / ((L : ℝ) + 1)) ∧
    (∀ (N L : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 → HasSum (infectionWeight N L β) 1) ∧
    (∀ (N L : ℕ) (β : ℝ), 0 ≤ β → β ≤ 1 → infectionWeight N L β 0 = (1 - β) ^ N) ∧
    (∀ (α ν : ℝ) (L : ℕ → ℕ), 0 < α → 0 ≤ ν → ν ≤ 1 →
      Tendsto (fun N : ℕ => (L N : ℝ) / N) atTop (𝓝 ν) →
      Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) 0) atTop (𝓝 (poissonCDF α 0)) ∧
      (0 < ν → ∀ r : ℕ, 0 < r → r ≤ ⌊1 / ν⌋₊ →
        Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) r) atTop
          (𝓝 (poissonCDF (α * (1 - r * ν)) r -
            poissonCDF (α * (1 - ((r : ℝ) - 1) * ν)) (r - 1)))) ∧
      (0 < ν → 1 / ν ∉ Set.range ((↑) : ℤ → ℝ) →
        Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) (⌊1 / ν⌋₊ + 1)) atTop
          (𝓝 (1 - poissonCDF (α * (1 - ⌊1 / ν⌋₊ * ν)) ⌊1 / ν⌋₊))) ∧
      (0 < ν → ∀ r : ℕ, ⌈1 / ν⌉₊ < r →
        Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) r) atTop (𝓝 0)) ∧
      (ν = 0 → ∀ r : ℕ,
        Tendsto (fun N : ℕ => infectionWeight N (L N) (α / N) r) atTop
          (𝓝 (Real.exp (-α) * α ^ r / r.factorial)))) := by
  refine ⟨infectionWeight_eq_real, fun N L β _ _ r => infectionWeight_eq_page N L β r,
    fun N L β _ _ r hr hLr => ?_, fun N L β h0 h1 r => infectionWeight_pos_iff h0 h1 N L r,
    fun N L β _ _ => hasSum_infectionWeight N L β,
    fun N L β _ _ => infectionWeight_zero_eq N L β, fun α ν L _ _ _ hL => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact infectionWeight_eq_deriv N L β s hLr
  · rw [poissonCDF_zero_right]
    exact tendsto_infectionWeight_zero α L
  · intro hν r hr0 hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hle : ((s + 1 : ℕ) : ℝ) * ν ≤ 1 := by
      have h1 : ((s + 1 : ℕ) : ℝ) ≤ 1 / ν :=
        (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
      calc ((s + 1 : ℕ) : ℝ) * ν ≤ 1 / ν * ν := by gcongr
        _ = 1 := by field_simp
    have hle' : (s : ℝ) * ν ≤ 1 := by
      refine le_trans ?_ hle
      gcongr
      exact_mod_cast Nat.le_succ s
    have h := tendsto_infectionWeight_succ α hL s
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at h
    rw [show ((s + 1 : ℕ) : ℝ) - 1 = s by push_cast; ring, Nat.add_sub_cancel]
    exact h
  · intro hν _
    have hlt : 1 < ((⌊1 / ν⌋₊ + 1 : ℕ) : ℝ) * ν := by
      have h1 := Nat.lt_floor_add_one (1 / ν)
      push_cast
      calc (1 : ℝ) = 1 / ν * ν := by field_simp
        _ < (⌊1 / ν⌋₊ + 1) * ν := by gcongr
    have hle : (⌊1 / ν⌋₊ : ℝ) * ν ≤ 1 := by
      have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / ν)
      calc (⌊1 / ν⌋₊ : ℝ) * ν ≤ 1 / ν * ν := by gcongr
        _ = 1 := by field_simp
    have h := tendsto_infectionWeight_succ α hL ⌊1 / ν⌋₊
    rw [max_eq_right (by linarith), max_eq_left (by linarith), mul_zero,
      poissonCDF_zero_left] at h
    exact h
  · intro hν r hr
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hge : 1 ≤ (s : ℝ) * ν := by
      have h1 : 1 / ν ≤ (s : ℝ) := Nat.ceil_le.mp (by omega)
      calc (1 : ℝ) = 1 / ν * ν := by field_simp
        _ ≤ s * ν := by gcongr
    have h := tendsto_infectionWeight_succ α hL s
    rw [max_eq_right (by push_cast; linarith), max_eq_right (by linarith), mul_zero,
      poissonCDF_zero_left, poissonCDF_zero_left, sub_self] at h
    exact h
  · rintro rfl r
    rcases r with _ | s
    · simpa [poissonCDF_zero_right] using tendsto_infectionWeight_zero α L
    · have h := tendsto_infectionWeight_succ α hL s
      simp only [mul_zero, sub_zero, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), mul_one] at h
      rw [show poissonCDF α (s + 1) - poissonCDF α s =
          Real.exp (-α) * α ^ (s + 1) / ((s + 1).factorial : ℝ) by
        unfold poissonCDF
        rw [sum_range_succ _ (s + 1)]
        ring] at h
      exact h

end Domains.Biology.Epidemiology.ReinfectionCounts
