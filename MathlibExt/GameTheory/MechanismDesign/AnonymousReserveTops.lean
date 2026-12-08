/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveMonotone
public import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-! # Where the best anonymous reserve is: triangular buyers, point masses, one shifted law

Lemma 9 of Jin, Lu, Tang and Xiao: for finitely many independent buyers with triangular laws
`TRI(v, q)` whose top values `v` are positive, some best anonymous reserve is one of the top values.
The source's §2.1 prints the parameters as `v ≥ 0` and `q ∈ [0, 1]`; the lemma assumes every
`v > 0`. Here `TRI(v, q)` with `0 < q < 1` is `triLaw θ` (`v = θ.v > 0`, `q = θ.r / (θ.v + θ.r)`),
and `TRI(v, 1)` with `v > 0` is the point mass `δ_v`, a buyer `point v`; both are inside the lemma's
scope. The finite-top statements here also allow `0` itself as a listed top (`point 0`). This is
about the top parameter: at `q = 0` and nominal `v > 0`, the printed CDF is `1` on `(0, v)`, and
right continuity forces the law to be `δ_0`; the nominal `v` is then not a support top. `TRI(∞)`
below is a separate limit law, not a finite-top buyer in Lemma 9.

Besides these finite-top buyers the kind `equalRevenue` allows the source's limit law `TRI(∞)`: any
probability law with `P(V ≤ t) = P(V < t) = t / (t + 1)` for `t ≥ 0`, which is `0` below `0`
(`triangularInfLaw` is one). Despite the constructor name it is a shifted law: `V + 1` has the
classical equal-revenue law with `P(V + 1 ≥ w) = 1 / w` for `w ≥ 1`. A single such buyer offered a
finite price `t > 0` accepts with probability `1 / (t + 1)` and pays `t` upon acceptance. The
expected receipt `t / (t + 1)` tends to `1` but is less than `1` at every finite price. This
buyer has no finite top; `reserveTops` contains the finite tops of the other buyers.

Ties buy: the auction with reserve `r` sells when the highest bid is at least `r`, so the revenue at
`r` uses `P(V < r)`, the left limit of the CDF. A triangular bidder qualifies at its top `v`
with probability `q`, and a bidder with fixed value `c` qualifies at reserve `c` with probability
one. Qualifying does not imply winning against another bidder. Above its finite top a bidder
falls below the reserve almost surely. The benchmark is the supremum of `anonymousReserveRevenue`
in `ℝ≥0∞` over reserves `r ≥ 0`, for a nonempty finite set of buyers.

Without `TRI(∞)` buyers (allowing the listed top `0` as well as the positive tops of Lemma 9):

* `anonymousReserveRevenue_le_of_no_top`: on `[r, s]` with no top in `[r, s)` the revenue does not
  decrease. In the interior each CDF is `1`, `0` or `t / (t + a)` with `a > 0`. At the endpoints
  the proof uses `P(V < t)`, so a bid equal to the reserve qualifies. A top at `s` is allowed;
  a top at `r` can cause a drop just above it. This step also allows `TRI(∞)` buyers.
* `exists_top_anonymousReserveRevenue_le`: a reserve at or below some top earns at most the reserve
  at some top at or above it; the proof uses the least such top.
* `anonymousReserveRevenue_eq_zero_of_lt_tops`: a reserve above every top earns `0`.
* `anonymousReserveBenchmark_eq_iSup_tops`, `exists_top_eq_anonymousReserveBenchmark`: the benchmark
  is the largest revenue at a top and is attained there. The best reserve need not be unique.

With `TRI(∞)` buyers the best reserve need not be a top:

* `anonymousReserveBenchmark_eq_tops_sup_tail`: for any number of `TRI(∞)` buyers the benchmark is
  the larger of the supremum of the revenues at the finite tops (`0` if there are none) and the
  supremum over the reserves above every top, where the revenue is nondecreasing
  (`monotoneOn_anonymousReserveRevenue_aboveTops`); `exists_top_eq_benchmark_of_tail_le` gives
  attainment at a top when there is a top and the tail supremum is no larger.
* `anonymousReserveRevenue_eq_of_lt_tops_of_unique`: with exactly one `TRI(∞)` buyer a reserve
  `r ≥ 0` above every top earns `r / (r + 1) < 1`, so no such reserve earns `1`.
* `anonymousReserveBenchmark_eq_tops_max_one`: with exactly one `TRI(∞)` buyer the benchmark is the
  larger of `1` and the supremum of the revenues at the finite tops (`0` if there are none). Whether
  some reserve attains it depends on the instance.
* `anonymousReserveRevenue_lt_one_of_lt_tops`, `anonymousReserveBenchmark_eq_one_of_tops_le_one`:
  with exactly one `TRI(∞)` buyer every reserve above every finite top earns less than `1`, and the
  benchmark is `1` when the revenue at every top is at most `1`.

`reserveTops_nonneg`: every finite top is nonnegative, from the buyer laws alone.

With two `TRI(∞)` buyers a reserve above every top can earn more than `1`: the second bid can exceed
the reserve. The tests check this at the reserve `3`.

The source proves the monotonicity between consecutive tops by differentiating the revenue; here it
comes from `anonymousReserveRevenue_le_of_revenue_monotone`, since every buyer's posted-price
revenue is nondecreasing there. Allowing `0` as a listed top extends the parameter range. The
source uses `TRI(∞)` in its worst-case and lower-bound instances (§3 and §5), not in Lemma 9.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), §2.1 (triangular laws, `TRI(∞)`) and Lemma 9, proved in Appendix E; *SIAM
J. Comput.* 49(5) (2020).
-/

open MeasureTheory Finset Set Filter Topology
open scoped ENNReal

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **The kinds of buyers.** A triangular law `triLaw θ`, a point mass `δ_c`, or the shifted limit
law `TRI(∞)` with CDF `t / (t + 1)` on `[0, ∞)`. The name `equalRevenue` refers to that limit law;
its posted-price revenue `t / (t + 1)` is not constant. -/
inductive ReserveBuyer
  | tri (θ : TriParam)
  | point (c : ℝ)
  | equalRevenue

namespace ReserveBuyer

/-- **The law of a buyer of the given kind.** `triLaw θ` for `tri θ`; `δ_c` with `c ≥ 0` for
`point c`; for `equalRevenue` any law with `P(V ≤ t) = P(V < t) = t / (t + 1)` for every `t ≥ 0`,
for instance `triangularInfLaw`. The `t = 0` case makes such a law vanish on `(-∞, 0)`. -/
def IsLaw : ReserveBuyer → Measure ℝ → Prop
  | tri θ, ν => ν = triLaw θ
  | point c, ν => 0 ≤ c ∧ ν = Measure.dirac c
  | equalRevenue, ν => ∀ t, 0 ≤ t → ν.real (Iic t) = t / (t + 1) ∧ ν.real (Iio t) = t / (t + 1)

/-- **The finite top of a buyer.** The top value `θ.v` of `triLaw θ` or the point `c` of `δ_c`;
`TRI(∞)` has none. -/
def tops : ReserveBuyer → Finset ℝ
  | tri θ => {θ.v}
  | point c => {c}
  | equalRevenue => ∅

/-- **The function `G` of one buyer on an interval without a top.** For `0 ≤ r < s` with no top of
the buyer in `[r, s)`, `cdfOn r` is continuous on `[r, s]`, agrees with the ordinary CDF `P(V ≤ x)`
for `x ∈ (r, s)`, and agrees with the strict lower tail `P(V < x)` at both ends `x = r` and `x = s`
(`cdfOn_spec`). It is `1` for a finite-top buyer whose top is below `r`, `t / (t + θ.r)` for a
triangular buyer whose top is at least `s`, `0` for a point mass at or above `s`, and `t / (t + 1)`
for `TRI(∞)`.

At the right end it can differ from the CDF: for a point mass at `s` it is `0 = P(V < s)` while
`P(V ≤ s) = 1`, because a bid equal to the reserve `s` qualifies. Outside `[r, s]`, or when a top
lies in `[r, s)`, it need not agree with either. -/
noncomputable def cdfOn (r : ℝ) : ReserveBuyer → ℝ → ℝ
  | tri θ => if θ.v < r then fun _ => 1 else fun x => x / (x + θ.r)
  | point c => if c < r then fun _ => 1 else fun _ => 0
  | equalRevenue => fun x => x / (x + 1)

/-- **The interior derivative of `cdfOn`.** Under the hypotheses of `cdfOn_spec`, `k.cdfOn' r x` is
the derivative of `k.cdfOn r` on `(r, s)`: `0` for the constant cases, `θ.r / (x + θ.r) ^ 2`
for a triangular buyer whose top is at least `s`, and `1 / (x + 1) ^ 2` for `TRI(∞)`. It says
nothing at the ends or at an atom. -/
noncomputable def cdfOn' (r : ℝ) : ReserveBuyer → ℝ → ℝ
  | tri θ => if θ.v < r then fun _ => 0 else fun x => θ.r / (x + θ.r) ^ 2
  | point _ => fun _ => 0
  | equalRevenue => fun x => 1 / (x + 1) ^ 2

end ReserveBuyer

open ReserveBuyer

private lemma hasDerivAt_div_self_add {a x : ℝ} (hx : x + a ≠ 0) :
    HasDerivAt (fun y => y / (y + a)) (a / (x + a) ^ 2) x := by
  have := (hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const a) hx
  refine this.congr_deriv ?_
  field_simp
  ring

private lemma mul_deriv_div_self_add_le {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    x * (a / (x + a) ^ 2) ≤ 1 - x / (x + a) := by
  have hxa : 0 < x + a := by linarith
  rw [show 1 - x / (x + a) = a / (x + a) by field_simp; ring, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) hxa]
  nlinarith [mul_pos ha hxa]

/-- **The six conditions for one buyer.** Let `ν` be a probability law of a buyer of kind `k`, and
let `0 ≤ r < s` with every finite top of `k` below `r` or at least `s`. Then `G = k.cdfOn r` and
`g = k.cdfOn' r` satisfy the six conditions of `anonymousReserveRevenue_le_of_revenue_monotone`: `G`
is continuous on `[r, s]`; `G` has derivative `g x` at every `x ∈ (r, s)`; `x * g x ≤ 1 - G x`
there; `P(V ≤ x) = G x` there; and `P(V < r) = G r` and `P(V < s) = G s` at the ends.

The strict tail at `s` admits a top at `s`, where a bid equal to the reserve qualifies. A top at `r`
is excluded: for a point mass at `r`, `P(V < r) = 0` while `P(V ≤ x) = 1` just above `r`, so no
continuous `G` meets both conditions. -/
lemma cdfOn_spec {k : ReserveBuyer} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hk : k.IsLaw ν)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (htop : ∀ v ∈ k.tops, v < r ∨ s ≤ v) :
    ContinuousOn (k.cdfOn r) (Icc r s) ∧
      (∀ x ∈ Ioo r s, HasDerivAt (k.cdfOn r) (k.cdfOn' r x) x) ∧
      (∀ x ∈ Ioo r s, x * k.cdfOn' r x ≤ 1 - k.cdfOn r x) ∧
      (∀ x ∈ Ioo r s, (ν (Iic x)).toReal = k.cdfOn r x) ∧
      (ν (Iio r)).toReal = k.cdfOn r r ∧ (ν (Iio s)).toReal = k.cdfOn r s := by
  cases k with
  | tri θ =>
    subst hk
    have hv := htop θ.v (by simp [tops])
    have ha := θ.r_pos
    by_cases h : θ.v < r
    · simp only [cdfOn, cdfOn', h, ite_true]
      refine ⟨continuousOn_const, fun x _ => hasDerivAt_const x 1, fun x _ => by simp, ?_, ?_, ?_⟩
      · intro x hx
        rw [triLaw_Iic, triCDFFun, ite_eq_left (h.le.trans hx.1.le),
          ENNReal.toReal_ofReal zero_le_one]
      · rw [triLaw_Iio, ite_eq_left h, ENNReal.toReal_ofReal zero_le_one]
      · rw [triLaw_Iio, ite_eq_left (h.trans hrs), ENNReal.toReal_ofReal zero_le_one]
    · have hsv : s ≤ θ.v := hv.resolve_left h
      simp only [cdfOn, cdfOn', h, ite_false]
      have hpos : ∀ x : ℝ, 0 ≤ x → x + θ.r ≠ 0 := fun x hx => by linarith
      refine ⟨ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const)
          fun x hx => hpos x (hr.trans hx.1),
        fun x hx => hasDerivAt_div_self_add (hpos x (hr.trans hx.1.le)),
        fun x hx => mul_deriv_div_self_add_le ha (hr.trans hx.1.le), ?_, ?_, ?_⟩
      · intro x hx
        have hx0 : 0 ≤ x := hr.trans hx.1.le
        rw [triLaw_Iic, triCDFFun, ite_eq_right (not_le.2 (hx.2.trans_le hsv)),
          ENNReal.toReal_ofReal (triG_nonneg ha x), triG, max_eq_left hx0]
      · rw [triLaw_Iio, ite_eq_right (not_lt.2 (hrs.le.trans hsv)),
          ENNReal.toReal_ofReal (triG_nonneg ha r), triG, max_eq_left hr]
      · rw [triLaw_Iio, ite_eq_right (not_lt.2 hsv), ENNReal.toReal_ofReal (triG_nonneg ha s), triG,
          max_eq_left (hr.trans hrs.le)]
  | point c =>
    obtain ⟨-, rfl⟩ := hk
    have hc := htop c (by simp [tops])
    by_cases h : c < r
    · simp only [cdfOn, cdfOn', h, ite_true]
      refine ⟨continuousOn_const, fun x _ => hasDerivAt_const x 1, fun x _ => by simp, ?_, ?_, ?_⟩
      · intro x hx
        rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem
          (show c ∈ Iic x from (h.trans hx.1).le)]; simp
      · rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_mem (show c ∈ Iio r from h)]
        simp
      · rw [Measure.dirac_apply' _ measurableSet_Iio,
          Set.indicator_of_mem (show c ∈ Iio s from h.trans hrs)]; simp
    · have hsc : s ≤ c := hc.resolve_left h
      simp only [cdfOn, cdfOn', h, ite_false]
      refine ⟨continuousOn_const, fun x _ => hasDerivAt_const x 0, fun x _ => by simp, ?_, ?_, ?_⟩
      · intro x hx
        rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem
          (show c ∉ Iic x from not_le.2 (hx.2.trans_le hsc))]; simp
      · rw [Measure.dirac_apply' _ measurableSet_Iio,
          Set.indicator_of_notMem (show c ∉ Iio r from not_lt.2 (hrs.le.trans hsc))]; simp
      · rw [Measure.dirac_apply' _ measurableSet_Iio,
          Set.indicator_of_notMem (show c ∉ Iio s from not_lt.2 hsc)]; simp
  | equalRevenue =>
    simp only [cdfOn, cdfOn']
    have hpos : ∀ x : ℝ, 0 ≤ x → x + 1 ≠ 0 := fun x hx => by linarith
    refine ⟨ContinuousOn.div continuousOn_id (continuousOn_id.add continuousOn_const)
        fun x hx => hpos x (hr.trans hx.1),
      fun x hx => hasDerivAt_div_self_add (hpos x (hr.trans hx.1.le)),
      fun x hx => mul_deriv_div_self_add_le one_pos (hr.trans hx.1.le), fun x hx => ?_, ?_, ?_⟩
    · exact (hk x (hr.trans hx.1.le)).1
    · exact (hk r hr).2
    · exact (hk s (hr.trans hrs.le)).2

variable {n : ℕ} [Nonempty (Fin n)] (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (kind : Fin n → ReserveBuyer)

/-- All finite tops of the buyers. -/
noncomputable def reserveTops : Finset ℝ := Finset.univ.biUnion fun i => (kind i).tops

variable {μ kind}

/-- **No top in `[r, s)`: the revenue does not decrease.** For a nonempty finite set of independent
buyers whose laws are of the given kinds, with any number of `TRI(∞)` buyers, and reserves
`0 ≤ r ≤ s` such that every finite top is below `r` or at least `s`, the reserve `s` earns at least
as much as the reserve `r`.

Lemma 9 of the source is stated for triangular buyers `TRI(v, q)` whose top values `v` are positive;
a point mass at `v > 0` is its case `q = 1`. Its proof shows this monotonicity between consecutive
tops. Here `0` is allowed as a listed top, and the market can also include `TRI(∞)` buyers.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), the monotonicity step of Lemma 9, proved in Appendix E; *SIAM J. Comput.*
49(5) (2020). -/
theorem anonymousReserveRevenue_le_of_no_top (hlaw : ∀ i, (kind i).IsLaw (μ i)) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (htop : ∀ v ∈ reserveTops kind, v < r ∨ s ≤ v) :
    anonymousReserveRevenue μ r ≤ anonymousReserveRevenue μ s := by
  rcases hrs.lt_or_eq with hrs | rfl
  · have hspec := fun i => cdfOn_spec (hlaw i) hr hrs fun v hv =>
      htop v (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hv⟩)
    exact anonymousReserveRevenue_le_of_revenue_monotone μ hr hrs.le
      (fun i => (kind i).cdfOn r) (fun i => (kind i).cdfOn' r) (fun i => (hspec i).1)
      (fun i => (hspec i).2.1) (fun i => (hspec i).2.2.1) (fun i => (hspec i).2.2.2.1)
      (fun i => (hspec i).2.2.2.2.1) (fun i => (hspec i).2.2.2.2.2)
  · exact le_rfl

/-- **Some top at or above a reserve earns at least as much.** For a nonempty finite set of
independent buyers whose laws are of the given kinds, with any number of `TRI(∞)` buyers, and a
reserve `r ≥ 0` at or below some finite top, some finite top `b ≥ r` earns at least as much as `r`.
The proof takes `b` to be the least top at or above `r`; the statement does not say which top it is.

Lemma 9 of the source is stated for triangular buyers `TRI(v, q)` whose top values `v` are positive;
a point mass at `v > 0` is its case `q = 1`. Here `0` is allowed as a listed top, and the market
can also include `TRI(∞)` buyers.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), Lemma 9, proved in Appendix E; *SIAM J. Comput.* 49(5) (2020). -/
theorem exists_top_anonymousReserveRevenue_le (hlaw : ∀ i, (kind i).IsLaw (μ i)) {r : ℝ}
    (hr : 0 ≤ r) (hex : ∃ v ∈ reserveTops kind, r ≤ v) :
    ∃ b ∈ reserveTops kind, r ≤ b ∧ anonymousReserveRevenue μ r ≤ anonymousReserveRevenue μ b := by
  classical
  set U := (reserveTops kind).filter (r ≤ ·)
  have hU : U.Nonempty := by
    obtain ⟨v, hv, hrv⟩ := hex
    exact ⟨v, Finset.mem_filter.2 ⟨hv, hrv⟩⟩
  set b := U.min' hU
  have hbU : b ∈ U := U.min'_mem hU
  obtain ⟨hb, hrb⟩ := Finset.mem_filter.1 hbU
  refine ⟨b, hb, hrb, anonymousReserveRevenue_le_of_no_top hlaw hr hrb fun v hv => ?_⟩
  by_cases hrv : r ≤ v
  · exact Or.inr (U.min'_le v (Finset.mem_filter.2 ⟨hv, hrv⟩))
  · exact Or.inl (lt_of_not_ge hrv)

omit [Nonempty (Fin n)] [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Above every top, a finite-top buyer bids below it almost surely.** If every finite top is
below `r` and buyer `i` is not a `TRI(∞)` buyer, then `P(V_i < r) = 1` and `P(V_i ≤ x) = 1` for
every `x ≥ r`. -/
lemma toReal_Iio_eq_one_of_lt_tops (hlaw : ∀ i, (kind i).IsLaw (μ i)) {r : ℝ}
    (htop : ∀ v ∈ reserveTops kind, v < r) {i : Fin n} (hi : kind i ≠ equalRevenue) :
    (μ i (Iio r)).toReal = 1 ∧ ∀ x, r ≤ x → (μ i (Iic x)).toReal = 1 := by
  have hmem : ∀ v ∈ (kind i).tops, v < r := fun v hv =>
    htop v (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hv⟩)
  have hl := hlaw i
  cases hk : kind i with
  | tri θ =>
    rw [hk] at hl hmem
    rw [show μ i = triLaw θ from hl]
    have h := hmem θ.v (by simp [tops])
    refine ⟨by rw [triLaw_Iio, ite_eq_left h, ENNReal.toReal_ofReal zero_le_one], fun x hx => ?_⟩
    rw [triLaw_Iic, triCDFFun, ite_eq_left (h.le.trans hx), ENNReal.toReal_ofReal zero_le_one]
  | point c =>
    rw [hk] at hl hmem
    rw [hl.2]
    have h := hmem c (by simp [tops])
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_mem (show c ∈ Iio r from h)]
      simp
    · rw [Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (show c ∈ Iic x from (h.trans_le hx).le)]; simp
  | equalRevenue => exact absurd hk hi

omit [Nonempty (Fin n)] in
/-- **An identity with one free entry.** For real numbers `F i` with `F j = 1` for every `j ≠ i₀`,
`∏ i, F i + ∑ i, (1 - F i) * ∏ j ∈ univ.erase i, F j = 1`: the product is `F i₀` and the sum is
`1 - F i₀`.

For independent bids and a nonnegative level `t`, put `F i = P(V_i ≤ t)`. If every bid other than
`i₀` is at most `t` almost surely, at most one exceeds `t` almost surely. The second-highest bid
therefore exceeds `t` with probability zero (`pi_lt_secondHighestBid_eq_zero_of_lt_tops`).
This holds at the one level `t`: profiles whose second-highest bid exceeds `t` may exist, but they
form a null set, and the second-highest bid can exceed lower levels. -/
lemma secondCDF_eq_one_of_single (F : Fin n → ℝ) (i₀ : Fin n) (hF : ∀ j, j ≠ i₀ → F j = 1) :
    (∏ i, F i) + ∑ i, (1 - F i) * ∏ j ∈ univ.erase i, F j = 1 := by
  classical
  have hp : ∏ i, F i = F i₀ :=
    Finset.prod_eq_single i₀ (fun j _ hj => hF j hj) (fun h => absurd (Finset.mem_univ i₀) h)
  have hs : ∑ i, (1 - F i) * ∏ j ∈ univ.erase i, F j = 1 - F i₀ := by
    rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [hF j hj, sub_self, zero_mul])
      (fun h => absurd (Finset.mem_univ i₀) h)]
    rw [Finset.prod_eq_one fun j hj => hF j (Finset.ne_of_mem_erase hj), mul_one]
  rw [hp, hs]; ring

/-- **Above every top the second-highest bid exceeds a level with probability zero.** For a nonempty
finite set of independent buyers whose laws are of the given kinds, with at most one `TRI(∞)` buyer,
and a nonnegative level `t` above every finite top, the bid profiles whose second-highest bid
exceeds `t` have probability zero: every other buyer bids at most `t` with probability one, and
`secondCDF_eq_one_of_single` applies. -/
lemma pi_lt_secondHighestBid_eq_zero_of_lt_tops (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hone : ∀ i j, kind i = equalRevenue → kind j = equalRevenue → i = j) {t : ℝ} (ht : 0 ≤ t)
    (htop : ∀ v ∈ reserveTops kind, v < t) :
    Measure.pi μ {b | t < secondHighestBid b} = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, ∀ j, j ≠ i₀ → kind j ≠ equalRevenue := by
    by_cases h : ∃ i, kind i = equalRevenue
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj hje => hj (hone j i hje hi)⟩
    · push Not at h
      exact ⟨Classical.arbitrary _, fun j _ => h j⟩
  have hD := secondCDF_eq_one_of_single (fun i => (μ i (Iic t)).toReal) i₀ fun j hj =>
    (toReal_Iio_eq_one_of_lt_tops hlaw htop (hi₀ j hj)).2 t le_rfl
  have h0 := toReal_pi_lt_secondHighestBid μ ht
  rw [hD, sub_self] at h0
  exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)

/-- **Without `TRI(∞)` buyers, above every top nothing sells.** For a nonempty finite set of
independent buyers whose laws are triangular laws or point masses, a reserve `r ≥ 0` above every top
earns `0`: with probability one every bid is below `r`. -/
theorem anonymousReserveRevenue_eq_zero_of_lt_tops (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hno : ∀ i, kind i ≠ equalRevenue) {r : ℝ} (hr : 0 ≤ r)
    (htop : ∀ v ∈ reserveTops kind, v < r) : anonymousReserveRevenue μ r = 0 := by
  rw [anonymousReserveRevenue_eq μ hr, ofReal_mul_pi_le_highestBid μ hr]
  simp_rw [(toReal_Iio_eq_one_of_lt_tops hlaw htop (hno _)).1]
  rw [Finset.prod_const_one, sub_self, mul_zero, ENNReal.ofReal_zero, zero_add]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) =>
    pi_lt_secondHighestBid_eq_zero_of_lt_tops hlaw (fun i _ hi => absurd hi (hno i))
      (hr.trans ht.le) fun v hv => (htop v hv).trans ht).trans ?_
  simp

/-- **One `TRI(∞)` buyer: above every top the revenue is `r / (r + 1)`.** For a nonempty finite set
of independent buyers whose laws are of the given kinds, exactly one of them `TRI(∞)`, a reserve
`r ≥ 0` above every finite top earns `r / (r + 1)`, which is less than `1`: only the `TRI(∞)` buyer
can bid at least `r`, with probability `1 / (r + 1)`, and then pays `r`. -/
theorem anonymousReserveRevenue_eq_of_lt_tops_of_unique (hlaw : ∀ i, (kind i).IsLaw (μ i))
    {i₀ : Fin n} (hi₀ : kind i₀ = equalRevenue) (hone : ∀ j, kind j = equalRevenue → j = i₀)
    {r : ℝ} (hr : 0 ≤ r) (htop : ∀ v ∈ reserveTops kind, v < r) :
    anonymousReserveRevenue μ r = ENNReal.ofReal (r / (r + 1)) := by
  classical
  rw [anonymousReserveRevenue_eq μ hr, ofReal_mul_pi_le_highestBid μ hr]
  have hprod : ∏ i, (μ i (Iio r)).toReal = r / (r + 1) := by
    rw [Finset.prod_eq_single i₀ (fun j _ hj => (toReal_Iio_eq_one_of_lt_tops hlaw htop
      fun h => hj (hone j h)).1) (fun h => absurd (Finset.mem_univ i₀) h)]
    have := hlaw i₀
    rw [hi₀] at this
    exact (this r hr).2
  have hint : ∫⁻ t in Ioi r, Measure.pi μ {b | t < secondHighestBid b} = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : r < t) =>
      pi_lt_secondHighestBid_eq_zero_of_lt_tops hlaw (fun i j hi hj => (hone i hi).trans
        (hone j hj).symm) (hr.trans ht.le) fun v hv => (htop v hv).trans ht).trans ?_
    simp
  rw [hint, add_zero, hprod]
  congr 1
  field_simp
  ring

/-- **Lemma 9: the benchmark is the best revenue at a top.** For a nonempty finite set of
independent buyers whose laws are triangular laws or point masses (no `TRI(∞)` buyer), the
anonymous-reserve benchmark is the largest revenue among the reserves at the finite tops.

Lemma 9 of the source is stated for triangular buyers `TRI(v, q)` whose top values `v` are positive;
a point mass at `v > 0` is its case `q = 1`. Here `0` is also allowed as a listed top.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), Lemma 9, proved in Appendix E; *SIAM J. Comput.* 49(5) (2020). -/
theorem anonymousReserveBenchmark_eq_iSup_tops (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hno : ∀ i, kind i ≠ equalRevenue) (hnn : ∀ v ∈ reserveTops kind, 0 ≤ v) :
    anonymousReserveBenchmark μ = ⨆ v ∈ reserveTops kind, anonymousReserveRevenue μ v := by
  refine le_antisymm (iSup₂_le fun r (hr : 0 ≤ r) => ?_)
    (iSup₂_le fun v hv => anonymousReserveRevenue_le_benchmark μ (hnn v hv))
  by_cases hex : ∃ v ∈ reserveTops kind, r ≤ v
  · obtain ⟨b, hb, -, hle⟩ := exists_top_anonymousReserveRevenue_le hlaw hr hex
    exact hle.trans (le_iSup₂ (f := fun v (_ : v ∈ reserveTops kind) =>
      anonymousReserveRevenue μ v) b hb)
  · push Not at hex
    rw [anonymousReserveRevenue_eq_zero_of_lt_tops hlaw hno hr hex]
    exact bot_le

/-- **Without `TRI(∞)` buyers there is a top.** Each buyer contributes one finite top, and there is
at least one buyer. -/
lemma reserveTops_nonempty (hno : ∀ i, kind i ≠ equalRevenue) : (reserveTops kind).Nonempty := by
  obtain i := Classical.arbitrary (Fin n)
  cases hk : kind i with
  | tri θ => exact ⟨θ.v, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, by simp [hk, tops]⟩⟩
  | point c => exact ⟨c, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, by simp [hk, tops]⟩⟩
  | equalRevenue => exact absurd hk (hno i)

omit [Nonempty (Fin n)] [∀ i, IsProbabilityMeasure (μ i)] in
/-- **The finite tops are nonnegative.** A triangular top `θ.v` is positive and a point mass `c`
comes with `0 ≤ c` in `ReserveBuyer.IsLaw`; `TRI(∞)` has no top. -/
lemma reserveTops_nonneg (hlaw : ∀ i, (kind i).IsLaw (μ i)) : ∀ v ∈ reserveTops kind, 0 ≤ v := by
  intro v hv
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
  have hl := hlaw i
  cases hk : kind i with
  | tri θ =>
    rw [hk] at hi
    simp only [tops, Finset.mem_singleton] at hi
    rw [hi]
    exact θ.v_pos.le
  | point c =>
    rw [hk] at hi hl
    simp only [tops, Finset.mem_singleton] at hi
    rw [hi]
    exact hl.1
  | equalRevenue =>
    rw [hk] at hi
    simp [tops] at hi

/-- **Lemma 9, attainment: some top is a best reserve.** For a nonempty finite set of independent
buyers whose laws are triangular laws or point masses (no `TRI(∞)` buyer), some finite top earns the
anonymous-reserve benchmark. Several tops can attain it.

Lemma 9 of the source is stated for triangular buyers `TRI(v, q)` whose top values `v` are positive;
a point mass at `v > 0` is its case `q = 1`. Here `0` is also allowed as a listed top.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), Lemma 9, proved in Appendix E; *SIAM J. Comput.* 49(5) (2020). -/
theorem exists_top_eq_anonymousReserveBenchmark (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hno : ∀ i, kind i ≠ equalRevenue) (hnn : ∀ v ∈ reserveTops kind, 0 ≤ v) :
    ∃ v ∈ reserveTops kind, anonymousReserveRevenue μ v = anonymousReserveBenchmark μ := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (reserveTops kind)
    (anonymousReserveRevenue μ) (reserveTops_nonempty hno)
  refine ⟨v, hv, ?_⟩
  rw [anonymousReserveBenchmark_eq_iSup_tops hlaw hno hnn]
  exact le_antisymm (le_iSup₂ (f := fun v (_ : v ∈ reserveTops kind) =>
    anonymousReserveRevenue μ v) v hv) (iSup₂_le fun w hw => hmax w hw)

/-- **The reserves above every top.** The reserves `r ≥ 0` above every finite top; with no finite
top, all `r ≥ 0`. -/
def aboveTops (kind : Fin n → ReserveBuyer) : Set ℝ := {r | 0 ≤ r ∧ ∀ v ∈ reserveTops kind, v < r}

/-- **The benchmark with `TRI(∞)` buyers.** For a nonempty finite set of independent buyers whose
laws are of the given kinds, with any number of `TRI(∞)` buyers, the anonymous-reserve benchmark is
the larger of the supremum of the revenues at the finite tops, taken as `0` if there are none, and
the supremum over the reserves above every top. The tail supremum is not computed here.

Lemma 9 of the source is stated for triangular buyers `TRI(v, q)` whose top values `v` are positive;
a point mass at `v > 0` is its case `q = 1`. Here `0` is allowed as a listed top, and the market
can also include `TRI(∞)` buyers.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, “Tight revenue gaps among simple mechanisms”,
arXiv:1804.00480v2 (2020), the method of Lemma 9, proved in Appendix E; *SIAM J. Comput.* 49(5)
(2020). -/
theorem anonymousReserveBenchmark_eq_tops_sup_tail (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hnn : ∀ v ∈ reserveTops kind, 0 ≤ v) :
    anonymousReserveBenchmark μ = (⨆ v ∈ reserveTops kind, anonymousReserveRevenue μ v) ⊔
      ⨆ r ∈ aboveTops kind, anonymousReserveRevenue μ r := by
  refine le_antisymm (iSup₂_le fun r (hr : 0 ≤ r) => ?_) (sup_le
    (iSup₂_le fun v hv => anonymousReserveRevenue_le_benchmark μ (hnn v hv))
    (iSup₂_le fun r hr => anonymousReserveRevenue_le_benchmark μ hr.1))
  by_cases hex : ∃ v ∈ reserveTops kind, r ≤ v
  · obtain ⟨b, hb, -, hle⟩ := exists_top_anonymousReserveRevenue_le hlaw hr hex
    exact le_sup_of_le_left (hle.trans (le_iSup₂ (f := fun v (_ : v ∈ reserveTops kind) =>
      anonymousReserveRevenue μ v) b hb))
  · push Not at hex
    exact le_sup_of_le_right (le_iSup₂ (f := fun r (_ : r ∈ aboveTops kind) =>
      anonymousReserveRevenue μ r) r ⟨hr, hex⟩)

/-- **Above every top the revenue is nondecreasing.** For a nonempty finite set of independent
buyers with finite triangular laws, nonnegative point masses, or `TRI(∞)` laws, compare two
nonnegative reserves above all finite tops. The larger reserve earns at least as much. This does
not specify a numerical upper bound when there is more than one `TRI(∞)` buyer. -/
theorem monotoneOn_anonymousReserveRevenue_aboveTops (hlaw : ∀ i, (kind i).IsLaw (μ i)) :
    MonotoneOn (anonymousReserveRevenue μ) (aboveTops kind) := fun _ hr _ _ hrs =>
  anonymousReserveRevenue_le_of_no_top hlaw hr.1 hrs fun v hv => Or.inl (hr.2 v hv)

/-- **A top is a best reserve when the tail is no larger.** For a nonempty finite set of independent
buyers whose laws are of the given kinds, if there is a finite top and the supremum over the
reserves above every top is at most the supremum of the revenues at the tops, some top earns the
benchmark. -/
theorem exists_top_eq_benchmark_of_tail_le (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hnn : ∀ v ∈ reserveTops kind, 0 ≤ v) (hne : (reserveTops kind).Nonempty)
    (htail : ⨆ r ∈ aboveTops kind, anonymousReserveRevenue μ r ≤
      ⨆ v ∈ reserveTops kind, anonymousReserveRevenue μ v) :
    ∃ v ∈ reserveTops kind, anonymousReserveRevenue μ v = anonymousReserveBenchmark μ := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (reserveTops kind)
    (anonymousReserveRevenue μ) hne
  have hsup : ⨆ w ∈ reserveTops kind, anonymousReserveRevenue μ w = anonymousReserveRevenue μ v :=
    le_antisymm (iSup₂_le fun w hw => hmax w hw)
      (le_iSup₂ (f := fun w (_ : w ∈ reserveTops kind) => anonymousReserveRevenue μ w) v hv)
  refine ⟨v, hv, ?_⟩
  rw [anonymousReserveBenchmark_eq_tops_sup_tail hlaw hnn, sup_eq_left.2 htail, hsup]

/-- **One `TRI(∞)` buyer: the benchmark is the larger of `1` and the tops.** For a nonempty finite
set of independent buyers whose laws are of the given kinds, exactly one of them `TRI(∞)`, the
anonymous-reserve benchmark is the larger of `1` and the supremum of the revenues at the finite
tops, taken as `0` if there are none.

The statement is this identity only. Its proof shows that the supremum over the reserves above every
top is `1`, from the value `r / (r + 1)` in `anonymousReserveRevenue_eq_of_lt_tops_of_unique`; when
a top earns more than `1`, the identity does not determine that tail supremum. Whether some reserve
attains the benchmark depends on the instance. -/
theorem anonymousReserveBenchmark_eq_tops_max_one (hlaw : ∀ i, (kind i).IsLaw (μ i))
    (hnn : ∀ v ∈ reserveTops kind, 0 ≤ v) {i₀ : Fin n} (hi₀ : kind i₀ = equalRevenue)
    (hone : ∀ j, kind j = equalRevenue → j = i₀) :
    anonymousReserveBenchmark μ = (⨆ v ∈ reserveTops kind, anonymousReserveRevenue μ v) ⊔ 1 := by
  rw [anonymousReserveBenchmark_eq_tops_sup_tail hlaw hnn]
  congr 1
  refine le_antisymm (iSup₂_le fun r hr => ?_) ?_
  · rw [anonymousReserveRevenue_eq_of_lt_tops_of_unique hlaw hi₀ hone hr.1 hr.2]
    exact ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (by linarith) (by linarith [hr.1]))
  · refine le_of_forall_lt fun c hc => ?_
    have hcfin : c ≠ ⊤ := ne_top_of_lt hc
    set c' := c.toReal
    have hc' : c' < 1 := by
      have := (ENNReal.toReal_lt_toReal hcfin ENNReal.one_ne_top).2 hc; simpa using this
    set m : ℝ := (insert 0 (reserveTops kind)).sup' (Finset.insert_nonempty 0 _) id
    have hm0 : 0 ≤ m := Finset.le_sup' id (Finset.mem_insert_self 0 _)
    have hmv : ∀ v ∈ reserveTops kind, v ≤ m := fun v hv =>
      Finset.le_sup' (f := id) (Finset.mem_insert_of_mem hv)
    set r : ℝ := m + 1 + 1 / (1 - c')
    have h1c : 0 < 1 - c' := by linarith
    have hr0 : 0 ≤ r := by positivity
    have hrA : r ∈ aboveTops kind := ⟨hr0, fun v hv => by
      have := hmv v hv; have : 0 < 1 / (1 - c') := by positivity
      linarith⟩
    refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun r (_ : r ∈ aboveTops kind) =>
      anonymousReserveRevenue μ r) r hrA)
    rw [anonymousReserveRevenue_eq_of_lt_tops_of_unique hlaw hi₀ hone hrA.1 hrA.2,
      ← ENNReal.ofReal_toReal hcfin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hr1 : 0 < r + 1 := by linarith
    rw [lt_div_iff₀ hr1]
    have : 1 < (r + 1) * (1 - c') := by
      have h2 : 1 / (1 - c') * (1 - c') = 1 := by field_simp
      nlinarith
    nlinarith

/-- **One `TRI(∞)` buyer: reserves above every top earn less than `1`.** For a nonempty finite set
of independent buyers whose laws are of the given kinds, exactly one of them `TRI(∞)`, a reserve
`r ≥ 0` above every finite top has expected receipt less than `1`. Its exact value is given by
`anonymousReserveRevenue_eq_of_lt_tops_of_unique`. -/
theorem anonymousReserveRevenue_lt_one_of_lt_tops (hlaw : ∀ i, (kind i).IsLaw (μ i))
    {i₀ : Fin n} (hi₀ : kind i₀ = equalRevenue) (hone : ∀ j, kind j = equalRevenue → j = i₀)
    {r : ℝ} (hr : 0 ≤ r) (htop : ∀ v ∈ reserveTops kind, v < r) :
    anonymousReserveRevenue μ r < 1 := by
  rw [anonymousReserveRevenue_eq_of_lt_tops_of_unique hlaw hi₀ hone hr htop, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos, div_lt_one (by linarith)]
  linarith

/-- **One `TRI(∞)` buyer and revenue at most `1` at every top: the benchmark is `1`.** For a
nonempty finite set of independent buyers whose laws are of the given kinds, exactly one of them
`TRI(∞)`, if the revenue at every finite top is at most `1` then the anonymous-reserve benchmark is
`1`. -/
theorem anonymousReserveBenchmark_eq_one_of_tops_le_one (hlaw : ∀ i, (kind i).IsLaw (μ i))
    {i₀ : Fin n} (hi₀ : kind i₀ = equalRevenue) (hone : ∀ j, kind j = equalRevenue → j = i₀)
    (hle : ∀ v ∈ reserveTops kind, anonymousReserveRevenue μ v ≤ 1) :
    anonymousReserveBenchmark μ = 1 := by
  rw [anonymousReserveBenchmark_eq_tops_max_one hlaw (reserveTops_nonneg hlaw) hi₀ hone]
  exact sup_eq_right.2 (iSup₂_le hle)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
