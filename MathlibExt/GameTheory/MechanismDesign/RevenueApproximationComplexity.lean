/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.FiniteSupportMenuRevenue
public import MathlibExt.GameTheory.MechanismDesign.ScalarSellingRevenue
public import Mathlib.Data.ENat.Lattice
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Menu-size-restricted revenue and the revenue approximation complexity

One additive buyer with values `v : ι → ℝ≥0` faces either a finite menu (`Menu`, with opting
out always available and ties broken toward the higher price) or a measurable incentive-compatible
and individually rational mechanism (`MeasurableSellingMechanism additiveValue`). For a law `μ`
of the values, `menuRevenue μ m` is the supremal revenue of menus with at most `m` entries besides
opting out, and `MeasurableSellingMechanism.optimalRevenue additiveValue μ` the supremal revenue of
all mechanisms. This file adds the revenue approximation complexity `C(n, ε)` of Babaioff,
Gonczarowski and Nisan: the least menu size whose supremal revenue is at least `1 - ε` times the
optimal revenue for every product law of `n` independent item values.

## Main definitions

* `IsEnoughMenuSize n ε C`: the menu size `C ≥ 0` (through `⌊C⌋`) is enough for `n` items and
  loss `ε`.
* `revenueApproximationComplexity n ε`: the least natural number that is enough, or `⊤`.

## Main results

* `menuRevenue_mono`, `menuRevenue_le_optimalRevenue`: bounded-menu revenue is monotone in the
  menu size and at most the optimal revenue.
* `optimalRevenue_eq_iSup_payment_nonneg`: the optimal revenue is also the supremum over
  mechanisms that never pay the buyer.
* `menuRevenue_eq_iSup_card_erase_outsideOffer`: listing the null entry `(0; 0)` as an offer does
  not count towards the menu size.
* `Menu.revenue_eq_of_offers_eq`, `iSup_lintegral_price_tieRule_eq_menuRevenue`: the revenue of
  a menu depends only on its offers, and bounded-menu revenue does not depend on how ties are
  broken.
* `menuRevenue_pi_eq_top`, `optimalRevenue_pi_eq_top`, `exists_monopolyRevenue_eq_top`,
  `Menu.revenue_lt_top`: these suprema can be infinite for a product law of independent item
  values, and then no finite menu attains `menuRevenue μ m` for `m ≥ 1`.
* `IsEnoughMenuSize.mono`, `revenueApproximationComplexity_le_iff`,
  `revenueApproximationComplexity_eq_top_iff`, `isLeast_revenueApproximationComplexity`: when
  some menu size is enough, `C(n, ε)` is the least real menu size that is enough, a natural
  number, and every larger size is enough; otherwise `C(n, ε) = ⊤`.

## Implementation notes

The source writes `Rev` as a supremum over menus of outcomes, possibly infinite. Here `Rev` is
taken over mechanisms given by measurable allocation and payment rules; the payments of
`MeasurableSellingMechanism` are real, and `optimalRevenue` integrates their positive parts,
which gives the same supremum as mechanisms with nonnegative payments
(`optimalRevenue_eq_iSup_payment_nonneg`). The loss `ε` is any real number and the factor
`1 - ε` is `ENNReal.ofReal (1 - ε)`, so that `(1 - ε) · ⊤ = ⊤` for `ε < 1`. A real menu size `C`
enters through `⌊C⌋₊`. No hypothesis `n ≥ 1` or `0 < ε < 1` is imposed.

## References

* [M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue
  Approximation*][babaioff2021menusize]
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue

variable {ι : Type*} [Fintype ι]

/-! ### Bounded-menu revenue and optimal revenue -/

/-- **Bounded-menu revenue is monotone in the menu size.** Let $\mu$ be a measure on
$\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer for finitely many items $\iota$. For an
integer $m \ge 0$ let $\mathrm{Rev}_m(\mu) \in [0, \infty]$ be the supremum, over finite sets $M$
of at most $m$ outcomes $(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$ and measurable choices
in which every type $v$ takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$ and
opting out (utility $0$, price $0$), with ties broken toward the higher price, of the integral of
the price paid. Then $m \le m'$ implies $\mathrm{Rev}_m(\mu) \le \mathrm{Rev}_{m'}(\mu)$.

Source: derived here. -/
theorem menuRevenue_mono (μ : Measure (Valuation ι)) : Monotone (menuRevenue μ) :=
  fun _ _ hmn => iSup₂_mono' fun M hM => ⟨M, hM.trans hmn, le_rfl⟩

/-- Two utility-maximizing, price-maximizing choices from the same offers charge the same price. -/
private theorem price_select_eq_of_offers_eq {M N : Menu ι} (h : M.offers = N.offers)
    (v : Valuation ι) : price (M.select v) = price (N.select v) := by
  have hM := M.isChoice v
  have hN := N.isChoice v
  rw [h] at hM
  have h₁ := hM.2 _ hN.1
  have h₂ := hN.2 _ hM.1
  have hu : utility v (N.select v) = utility v (M.select v) := le_antisymm h₁.1 h₂.1
  exact le_antisymm (h₂.2 hu.symm) (h₁.2 hu)

/-- **The revenue of a menu depends only on its offers.** Let $\iota$ be a finite set of items,
$\mu$ a measure on $\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer, and $M$ a finite
set of outcomes $(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$. For any two measurable choices
in which every type $v$ takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$ and
opting out (utility $0$, price $0$), with ties broken toward the higher price, the integrals of the
price paid against $\mu$ agree, however ties between options of equal utility and equal price are
broken.

Source: derived here. -/
theorem Menu.revenue_eq_of_offers_eq {M N : Menu ι} (h : M.offers = N.offers)
    (μ : Measure (Valuation ι)) : M.revenue μ = N.revenue μ :=
  lintegral_congr fun v => by rw [price_select_eq_of_offers_eq h v]

open scoped Classical in
/-- **The null entry does not count towards the menu size.** Let $\iota$ be a finite set of items,
$\mu$ a measure on $\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer, and $m \ge 0$ an
integer. The supremum $\mathrm{Rev}_m(\mu)$, over finite sets $M$ of at most $m$ outcomes
$(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$ and measurable choices in which every type $v$
takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$ and opting out (utility $0$,
price $0$), with ties broken toward the higher price, of the integral of the price paid, does not
change when $M$ may hold at most $m$ outcomes other than the null entry $(\vec 0; 0)$.

Source: derived here. -/
theorem menuRevenue_eq_iSup_card_erase_outsideOffer (μ : Measure (Valuation ι)) (m : ℕ) :
    menuRevenue μ m =
      ⨆ (M : Menu ι) (_ : (M.offers.erase outsideOffer).card ≤ m), M.revenue μ := by
  apply le_antisymm
  · exact iSup₂_mono' fun M hM => ⟨M, (Finset.card_erase_le).trans hM, le_rfl⟩
  · refine iSup₂_le fun M hM => ?_
    rw [← M.compress_revenue μ]
    refine le_iSup₂_of_le M.compress (le_trans (Finset.card_le_card fun e he => ?_) hM) le_rfl
    obtain ⟨heM, heO, -⟩ := Finset.mem_filter.mp he
    exact Finset.mem_erase.mpr ⟨heO, heM⟩

/-- **Bounded-menu revenue is at most the optimal revenue.** Let $\iota$ be a finite set of items,
$\mu$ a measure on $\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer, and $m \ge 0$ an
integer. The supremum $\mathrm{Rev}_m(\mu)$, over finite sets $M$ of at most $m$ outcomes
$(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$ and measurable choices in which every type $v$
takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$ and opting out (utility $0$,
price $0$), with ties broken toward the higher price, of the integral of the price paid, is at most
$\mathrm{Rev}(\mu)$: the supremum of $\int \max(p, 0)\, d\mu$ over pairs of Borel measurable maps
$x : \mathbb{R}_{\ge 0}^\iota \to [0,1]^\iota$ and $p : \mathbb{R}_{\ge 0}^\iota \to \mathbb{R}$
such that every type $v$ weakly prefers $(x(v); p(v))$ to every $(x(w); p(w))$ (incentive
compatibility) and to opting out, $\sum_i x_i(v) v_i - p(v) \ge 0$ (individual rationality).

Source: derived here. -/
theorem menuRevenue_le_optimalRevenue (μ : Measure (Valuation ι)) (m : ℕ) :
    menuRevenue μ m ≤ MeasurableSellingMechanism.optimalRevenue (additiveValue (ι := ι)) μ :=
  iSup₂_le fun N _ => N.toMeasurableSellingMechanism_positiveRevenue μ ▸
    le_iSup (fun M : MeasurableSellingMechanism (additiveValue (ι := ι)) => M.positiveRevenue μ)
      N.toMeasurableSellingMechanism

/-- **Optimal revenue from mechanisms that never pay the buyer.** Let $\mu$ be a measure on
$\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer for finitely many items $\iota$.
Consider pairs of Borel measurable maps $x : \mathbb{R}_{\ge 0}^\iota \to [0,1]^\iota$ and
$p : \mathbb{R}_{\ge 0}^\iota \to \mathbb{R}$ such that every type $v$ weakly prefers
$(x(v); p(v))$ to every $(x(w); p(w))$ and to opting out: $\sum_i x_i(w) v_i - p(w) \le
\sum_i x_i(v) v_i - p(v)$ and $0 \le \sum_i x_i(v) v_i - p(v)$. The supremum of
$\int \max(p, 0)\, d\mu$ over all such pairs equals the supremum of $\int p\, d\mu \in [0, \infty]$
over those with $p \ge 0$.

Source: derived here. -/
theorem optimalRevenue_eq_iSup_payment_nonneg (μ : Measure (Valuation ι)) :
    MeasurableSellingMechanism.optimalRevenue (additiveValue (ι := ι)) μ =
      ⨆ (M : MeasurableSellingMechanism (additiveValue (ι := ι))) (_ : ∀ v, 0 ≤ M.payment v),
        ∫⁻ v, ENNReal.ofReal (M.payment v) ∂μ := by
  have hvalue : ∀ (v : Valuation ι) a, 0 ≤ additiveValue v a := fun v a =>
    Finset.sum_nonneg fun i _ => mul_nonneg (a i).2.1 (v i).2
  have hzero : ∀ a, additiveValue (0 : Valuation ι) a = 0 := fun a => by simp [additiveValue]
  apply le_antisymm
  · refine iSup_le fun M => ?_
    have hnn : ∀ v, 0 ≤ (M.normalize 0 hvalue).payment v := fun v =>
      sub_nonneg.mpr (M.payment_le_of_zeroValue 0 hzero v)
    refine le_trans ?_ (le_iSup₂_of_le (M.normalize 0 hvalue) hnn le_rfl)
    refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    change M.payment v ≤ M.payment v - M.payment 0
    have h0 := M.ir 0
    rw [hzero] at h0
    linarith
  · exact iSup₂_le fun M _ =>
      le_iSup (fun M : MeasurableSellingMechanism (additiveValue (ι := ι)) => M.positiveRevenue μ) M

/-! ### Tie-breaking -/

/-- The offer with the same allocation and its price multiplied by `a`. -/
private def scaleOffer (a : ℝ≥0) (e : Offer ι) : Offer ι :=
  ⟨e.allocation, e.allocation_le_one, a * e.price⟩

omit [Fintype ι] in
private theorem price_map_scaleOffer (a : ℝ≥0) (c : Option (Offer ι)) :
    price (c.map (scaleOffer a)) = a * price c := by
  cases c <;> simp [price, scaleOffer]

private theorem utility_map_scaleOffer (a : ℝ≥0) (v : Valuation ι) (c : Option (Offer ι)) :
    utility v (c.map (scaleOffer a)) = utility v c + (1 - (a : ℝ)) * price c := by
  cases c with
  | none => simp [utility, price]
  | some e =>
    simp only [Option.map_some, utility, scaleOffer, price, NNReal.coe_mul]
    ring

/-- Scaling every price by `a < 1` makes every utility-maximizing choice cost at least `a` times
the price-maximizing choice of the original menu. -/
private theorem mul_price_select_le_of_scale [DecidableEq (Offer ι)] (M : Menu ι) {a : ℝ≥0}
    (ha : a < 1) (v : Valuation ι) {c : Option (Offer ι)}
    (hc : Available (M.offers.image (scaleOffer a)) c)
    (hmax : ∀ d, Available (M.offers.image (scaleOffer a)) d → utility v d ≤ utility v c) :
    a * price (M.select v) ≤ price c := by
  -- `c` is the scaled copy of an available option `c₀` of `M`.
  obtain ⟨c₀, hc₀, rfl⟩ : ∃ c₀, Available M.offers c₀ ∧ c₀.map (scaleOffer a) = c := by
    cases c with
    | none => exact ⟨none, trivial, rfl⟩
    | some e =>
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨some e₀, he₀, rfl⟩
  have hsel := M.isChoice v
  have havail : Available (M.offers.image (scaleOffer a)) ((M.select v).map (scaleOffer a)) := by
    cases hs : M.select v with
    | none => trivial
    | some e =>
      have he := hsel.1
      rw [hs] at he
      exact Finset.mem_image_of_mem _ he
  have h₁ := hmax _ havail
  rw [utility_map_scaleOffer, utility_map_scaleOffer] at h₁
  have h₂ := (hsel.2 c₀ hc₀).1
  have hpos : (0 : ℝ) < 1 - (a : ℝ) := sub_pos.mpr (by exact_mod_cast ha)
  have hp : (price (M.select v) : ℝ) ≤ price c₀ :=
    le_of_mul_le_mul_left (by linarith) hpos
  rw [price_map_scaleOffer]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp) zero_le

open scoped Classical in
/-- **Bounded-menu revenue does not depend on how ties are broken.** Let $\iota$ be a finite set of
items, $\mu$ a measure on $\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer, and
$m \ge 0$ an integer. Let a rule assign to every finite set $S$ of outcomes
$(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$ and every type $v$ an option of greatest
utility $\sum_i x_i v_i - p$ among $S$ and opting out (utility $0$, price $0$), with ties broken
in any way, measurable or not. The supremum, over the sets $S$ with at most $m$ outcomes other
than the null entry $(\vec 0; 0)$, of the integral against $\mu$ of the price this rule charges
(the lower Lebesgue integral when that price is not measurable) equals $\mathrm{Rev}_m(\mu)$: the
supremum, over finite sets $M$ of at most $m$ outcomes and measurable choices in which every type
takes an option of greatest utility among $M$ and opting out, with ties broken toward the higher
price, of the integral of the price paid.

Source: [M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue
Approximation* (Appendix B.2)][babaioff2021menusize], which states it for $\mathrm{Rev}_C$ with
$C \ge 1$ and for $\mathrm{Rev}$, both taken over menus of outcomes. -/
theorem iSup_lintegral_price_tieRule_eq_menuRevenue
    (rule : Finset (Offer ι) → Valuation ι → Option (Offer ι))
    (hrule : ∀ S v, Available S (rule S v) ∧
      ∀ d, Available S d → utility v d ≤ utility v (rule S v))
    (μ : Measure (Valuation ι)) (m : ℕ) :
    ⨆ (S : Finset (Offer ι)) (_ : (S.erase outsideOffer).card ≤ m),
        ∫⁻ v, (price (rule S v) : ℝ≥0∞) ∂μ = menuRevenue μ m := by
  apply le_antisymm
  · rw [menuRevenue_eq_iSup_card_erase_outsideOffer]
    refine iSup₂_le fun S hS => ?_
    obtain ⟨N, hN⟩ := exists_menu_with_offers S
    refine le_trans (lintegral_mono fun v => ?_) (le_iSup₂_of_le N (hN ▸ hS) le_rfl)
    have hc := N.isChoice v
    rw [hN] at hc
    have h₁ := hc.2 _ (hrule S v).1
    have hu := le_antisymm h₁.1 ((hrule S v).2 _ hc.1)
    exact ENNReal.coe_le_coe.mpr (h₁.2 hu)
  · refine iSup₂_le fun M hM => ENNReal.le_of_forall_lt_one_mul_le fun a ha => ?_
    lift a to ℝ≥0 using ha.ne_top
    have ha' : a < 1 := by exact_mod_cast ha
    let S := M.offers.image (scaleOffer a)
    refine le_iSup₂_of_le S (Finset.card_erase_le.trans (Finset.card_image_le.trans hM)) ?_
    rw [Menu.revenue, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun v => ?_
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.mpr
      (mul_price_select_le_of_scale M ha' v (hrule S v).1 (hrule S v).2)

/-! ### Infinite revenue -/

/-- **A finite menu earns finite revenue from a finite measure.** Let $\iota$ be a finite set of
items, $\mu$ a finite measure on $\mathbb{R}_{\ge 0}^\iota$, the values of one additive buyer, and
$M$ a finite set of outcomes $(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$, with a measurable
choice in which every type $v$ takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$
and opting out (utility $0$, price $0$), with ties broken toward the higher price. The integral
against $\mu$ of the price paid is finite.

Source: derived here. -/
theorem Menu.revenue_lt_top (M : Menu ι) (μ : Measure (Valuation ι)) [IsFiniteMeasure μ] :
    M.revenue μ < ∞ := by
  rw [M.revenue_eq_sum]
  exact ENNReal.sum_lt_top.mpr fun e _ =>
    ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ _)

/-- **Infinite bounded-menu revenue for a product law.** Let $\iota$ be a nonempty finite set of
items and $\nu$ a probability distribution on $\mathbb{R}_{\ge 0}$ whose monopoly revenue
$\sup_{t \ge 0} t \cdot \nu([t, \infty))$ is infinite, and let $\nu^\iota$ be the law of
independent item values with distribution $\nu$ each. For every $m \ge 1$,
$\mathrm{Rev}_m(\nu^\iota) = \infty$: the supremum, over finite sets $M$ of at most $m$ outcomes
$(x; p) \in [0,1]^\iota \times \mathbb{R}_{\ge 0}$ and measurable choices in which every type $v$
takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$ and opting out (utility $0$,
price $0$), with ties broken toward the higher price, of the integral of the price paid against
$\nu^\iota$, is infinite.

Source: [M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue
Approximation* (footnote 8, pp. 8–9; §2.7, proof of Theorem 1.1, p. 24)][babaioff2021menusize],
which notes, for a product law in which the optimal revenue from one of the items alone is
infinite, that by Myerson's theorem a suitably chosen posted price for that item alone earns more
than any given amount; the form here, for independent identically distributed values with
infinite monopoly revenue and every $m \ge 1$, is derived here. -/
theorem menuRevenue_pi_eq_top [Nonempty ι] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : monopolyRevenue ν = ∞) {m : ℕ} (hm : 1 ≤ m) :
    menuRevenue (Measure.pi fun _ : ι => ν) m = ∞ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine top_unique (le_trans ?_ (menuRevenue_mono _ hm))
  rw [menuRevenue_one, ← hν]
  unfold monopolyRevenue bundleRevenue
  refine iSup_le fun t => le_iSup_of_le t ?_
  -- Posting `t` for the bundle sells whenever item `i` alone is worth `t`.
  have hsub : Function.eval i ⁻¹' Ici t ⊆ {v : Valuation ι | t ≤ bundleValue v} := by
    intro v hv
    have h := Finset.single_le_sum (f := fun j => v j) (fun j _ => zero_le) (Finset.mem_univ i)
    exact le_trans hv h
  have hmeas := (measurePreserving_eval (fun _ : ι => ν) i).measure_preimage (s := Ici t)
    measurableSet_Ici.nullMeasurableSet
  change (t : ℝ≥0∞) * ν (Ici t) ≤
    (t : ℝ≥0∞) * (Measure.pi fun _ : ι => ν) {v | t ≤ bundleValue v}
  rw [← hmeas]
  exact mul_le_mul_right (measure_mono hsub) _

/-- **Infinite optimal revenue for a product law.** Let $\iota$ be a nonempty finite set of items
and $\nu$ a probability distribution on $\mathbb{R}_{\ge 0}$ whose monopoly revenue
$\sup_{t \ge 0} t \cdot \nu([t, \infty))$ is infinite, and let $\nu^\iota$ be the law of
independent item values with distribution $\nu$ each. Then $\mathrm{Rev}(\nu^\iota) = \infty$:
the supremum of $\int \max(p, 0)\, d\nu^\iota$ over pairs of Borel measurable maps
$x : \mathbb{R}_{\ge 0}^\iota \to [0,1]^\iota$ and $p : \mathbb{R}_{\ge 0}^\iota \to \mathbb{R}$
such that every type $v$ weakly prefers $(x(v); p(v))$ to every $(x(w); p(w))$ and to opting
out, $\sum_i x_i(v) v_i - p(v) \ge 0$, is infinite.

Source: [M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue
Approximation* (footnote 8, pp. 8–9; §2.7, proof of Theorem 1.1, p. 24)][babaioff2021menusize],
which notes, for a product law in which the optimal revenue from one of the items alone is
infinite, that by Myerson's theorem a suitably chosen posted price for that item alone earns more
than any given amount; the form here, for independent identically distributed values with
infinite monopoly revenue, is derived here. -/
theorem optimalRevenue_pi_eq_top [Nonempty ι] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : monopolyRevenue ν = ∞) :
    MeasurableSellingMechanism.optimalRevenue (additiveValue (ι := ι))
      (Measure.pi fun _ : ι => ν) = ∞ :=
  top_unique ((menuRevenue_pi_eq_top ν hν le_rfl).ge.trans (menuRevenue_le_optimalRevenue _ 1))

/-- **A distribution with infinite monopoly revenue.** There is a probability distribution $\nu$
on $\mathbb{R}_{\ge 0}$ with $\sup_{t \ge 0} t \cdot \nu([t, \infty)) = \infty$.

Source: derived here. -/
theorem _root_.MathlibExt.GameTheory.MechanismDesign.exists_monopolyRevenue_eq_top :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ monopolyRevenue ν = ∞ := by
  -- Mass `2⁻¹ ^ (k + 1)` at `4 ^ (k + 1)`: posting that price earns `2 ^ (k + 1)`.
  let ν : Measure ℝ≥0 :=
    Measure.sum fun k : ℕ => ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((4 : ℝ≥0) ^ (k + 1))
  have htwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨ν, ⟨?_⟩, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one, pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, htwo]
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    let k := ⌈r⌉₊
    have hmass : (2 : ℝ≥0∞)⁻¹ ^ (k + 1) ≤ ν (Ici ((4 : ℝ≥0) ^ (k + 1))) := by
      calc (2 : ℝ≥0∞)⁻¹ ^ (k + 1)
          = (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((4 : ℝ≥0) ^ (k + 1)))
              (Ici ((4 : ℝ≥0) ^ (k + 1))) := by
            rw [smul_apply, Measure.dirac_apply_of_mem (mem_Ici.mpr le_rfl), smul_eq_mul, mul_one]
        _ ≤ ν (Ici ((4 : ℝ≥0) ^ (k + 1))) := Measure.le_iff'.1 (Measure.le_sum (fun k : ℕ =>
              ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac ((4 : ℝ≥0) ^ (k + 1))) k) _
    have hfour : (4 : ℝ≥0∞) * 2⁻¹ = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, htwo, mul_one]
    have hk : (r : ℝ≥0∞) ≤ 2 ^ (k + 1) := by
      have h₁ : (r : ℝ≥0∞) ≤ k := by exact_mod_cast Nat.le_ceil r
      have h₂ : (k : ℝ≥0∞) ≤ 2 ^ (k + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two
          (Nat.lt_succ_self k))).le
      exact h₁.trans h₂
    refine hk.trans (le_iSup_of_le ((4 : ℝ≥0) ^ (k + 1)) ?_)
    change (2 : ℝ≥0∞) ^ (k + 1) ≤ (((4 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞) * ν (Ici _)
    rw [← hfour, mul_pow]
    push_cast
    exact mul_le_mul_right hmass _

/-! ### The revenue approximation complexity -/

/-- **Menu sizes enough for revenue approximation.** Let $n \ge 0$ be a number of items (possibly
zero, in which case $F$ below is the unit mass on the single point of $\mathbb{R}_{\ge 0}^0$),
$\varepsilon \in \mathbb{R}$ a loss and $C \ge 0$ a real menu size. The size $C$ is enough for $n$
items and loss $\varepsilon$ when every product $F = F_1 \times \dots \times F_n$ of probability
distributions $F_1, \dots, F_n$ on $\mathbb{R}_{\ge 0}$, the law of one additive buyer's
independent values $v = (v_1, \dots, v_n)$, satisfies

$$\max(1 - \varepsilon, 0) \cdot \mathrm{Rev}(F) \le \mathrm{Rev}_{\lfloor C \rfloor}(F)$$

in $[0, \infty]$, with $0 \cdot \infty = 0$. For an integer $m \ge 0$, $\mathrm{Rev}_m(F)$ is the
supremum, over finite sets $M$ of at most $m$ outcomes $(x; p) \in [0,1]^n \times
\mathbb{R}_{\ge 0}$ and measurable choices in which every type $v$ takes an option of greatest
utility $\sum_i x_i v_i - p$ among $M$ and opting out (utility $0$, price $0$), with ties broken
toward the higher price, of the integral of the price paid. $\mathrm{Rev}(F)$ is the supremum of
$\int \max(p, 0)\, dF$ over pairs of Borel measurable maps $x : \mathbb{R}_{\ge 0}^n \to [0,1]^n$
and $p : \mathbb{R}_{\ge 0}^n \to \mathbb{R}$ such that every type $v$ weakly prefers
$(x(v); p(v))$ to every $(x(w); p(w))$ (incentive compatibility) and to opting out,
$\sum_i x_i(v) v_i - p(v) \ge 0$ (individual rationality).

Source: introduced here, for the condition defining the revenue approximation complexity of
[M. Babaioff, Y. A. Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue
Approximation* (Definition 1.2)][babaioff2021menusize], which is stated there for $n \ge 1$,
$\varepsilon > 0$ and real $C \ge 0$, with $\mathrm{Rev}_C$ and $\mathrm{Rev}$ taken over menus of
outcomes (Definitions 1.1 and 2.4) and $(1 - \varepsilon) \cdot \infty = \infty$ (footnote 28). -/
def IsEnoughMenuSize (n : ℕ) (ε : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (F : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (F i)],
    ENNReal.ofReal (1 - ε) *
        MeasurableSellingMechanism.optimalRevenue (additiveValue (ι := Fin n)) (Measure.pi F) ≤
      menuRevenue (Measure.pi F) ⌊C⌋₊

/-- **Revenue approximation complexity.** For a number of items $n \ge 0$ (possibly zero) and a
loss $\varepsilon \in \mathbb{R}$, $C(n, \varepsilon) \in \{0, 1, 2, \dots\} \cup \{\infty\}$ is
the least integer $m \ge 0$ such that every product $F = F_1 \times \dots \times F_n$ of
probability distributions on $\mathbb{R}_{\ge 0}$, the law of one additive buyer's independent
values, satisfies $\max(1 - \varepsilon, 0) \cdot \mathrm{Rev}(F) \le \mathrm{Rev}_m(F)$ in
$[0, \infty]$, with $0 \cdot \infty = 0$; it is $\infty$ when there is no such $m$. Here
$\mathrm{Rev}_m(F)$ is the supremum, over finite sets $M$ of at most $m$ outcomes
$(x; p) \in [0,1]^n \times \mathbb{R}_{\ge 0}$ and measurable choices in which every type $v$
takes an option of greatest utility $\sum_i x_i v_i - p$ among $M$ and opting out (utility $0$,
price $0$), with ties broken toward the higher price, of the integral of the price paid, and
$\mathrm{Rev}(F)$ is the supremum of $\int \max(p, 0)\, dF$ over pairs of Borel measurable maps
$x : \mathbb{R}_{\ge 0}^n \to [0,1]^n$ and $p : \mathbb{R}_{\ge 0}^n \to \mathbb{R}$ such that
every type $v$ weakly prefers $(x(v); p(v))$ to every $(x(w); p(w))$ and to opting out.

Source: introduced here, for the revenue approximation complexity of [M. Babaioff, Y. A.
Gonczarowski and N. Nisan, *The Menu-Size Complexity of Revenue Approximation*
(Definition 1.2)][babaioff2021menusize], which is defined there for $n \ge 1$ and
$\varepsilon > 0$ as the smallest real $C \ge 0$ with
$\mathrm{Rev}_C(F_1 \times \dots \times F_n) \ge (1 - \varepsilon) \cdot
\mathrm{Rev}(F_1 \times \dots \times F_n)$ for all $F_1, \dots, F_n$. -/
noncomputable def revenueApproximationComplexity (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : IsEnoughMenuSize n ε m), (m : ℕ∞)

variable {n : ℕ} {ε : ℝ}

/-- **Larger menu sizes stay enough.** For a number of items $n \ge 0$, a loss
$\varepsilon \in \mathbb{R}$ and real menu sizes $0 \le C \le D$: if $C$ is enough for $n$ items
and loss $\varepsilon$, so is $D$. Here $C$ is enough when
$\max(1 - \varepsilon, 0) \cdot \mathrm{Rev}(F) \le \mathrm{Rev}_{\lfloor C \rfloor}(F)$ in
$[0, \infty]$, with $0 \cdot \infty = 0$, for every product $F$ of $n$ probability distributions
on $\mathbb{R}_{\ge 0}$; $\mathrm{Rev}_m(F)$ is the supremum of the expected price paid over
finite menus of at most $m$ outcomes $(x; p) \in [0,1]^n \times \mathbb{R}_{\ge 0}$ besides opting
out, every type $v$ taking an option of greatest utility $\sum_i x_i v_i - p$ with ties broken
toward the higher price, and $\mathrm{Rev}(F)$ is the supremum of $\int \max(p, 0)\, dF$ over
measurable incentive-compatible and individually rational mechanisms with allocations
$x(v) \in [0,1]^n$ and real payments $p(v)$.

Source: derived here. -/
theorem IsEnoughMenuSize.mono {C D : ℝ≥0} (hCD : C ≤ D) (hC : IsEnoughMenuSize n ε C) :
    IsEnoughMenuSize n ε D :=
  fun F _ => (hC F).trans (menuRevenue_mono _ (Nat.floor_mono hCD))

private theorem isEnoughMenuSize_floor_iff {C : ℝ≥0} :
    IsEnoughMenuSize n ε (⌊C⌋₊ : ℝ≥0) ↔ IsEnoughMenuSize n ε C := by
  simp only [IsEnoughMenuSize, Nat.floor_natCast]

private theorem revenueApproximationComplexity_le_natCast_iff (k : ℕ) :
    revenueApproximationComplexity n ε ≤ k ↔ IsEnoughMenuSize n ε k := by
  refine ⟨fun h => ?_, fun h => iInf₂_le k h⟩
  have hlt : revenueApproximationComplexity n ε < (k + 1 : ℕ) :=
    h.trans_lt (by exact_mod_cast Nat.lt_succ_self k)
  obtain ⟨j, hj⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hjE, hjk⟩ := iInf_lt_iff.mp hj
  have hjk' : (j : ℝ≥0) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hjk)
  exact hjE.mono hjk'

/-- **Comparing the revenue approximation complexity with a menu size.** For a number of items
$n \ge 0$, a loss $\varepsilon \in \mathbb{R}$ and a real menu size $C \ge 0$:
$C(n, \varepsilon) \le \lfloor C \rfloor$ in $\{0, 1, 2, \dots\} \cup \{\infty\}$ if and only if
$C$ is enough for $n$ items and loss $\varepsilon$, that is,
$\max(1 - \varepsilon, 0) \cdot \mathrm{Rev}(F) \le \mathrm{Rev}_{\lfloor C \rfloor}(F)$ in
$[0, \infty]$, with $0 \cdot \infty = 0$, for every product $F$ of $n$ probability distributions
on $\mathbb{R}_{\ge 0}$. Here $C(n, \varepsilon)$ is the least integer $m \ge 0$ that is enough, or
$\infty$ if there is none, $\mathrm{Rev}_m(F)$ is the supremum of the expected price paid over
finite menus of at most $m$ outcomes $(x; p) \in [0,1]^n \times \mathbb{R}_{\ge 0}$ besides opting
out, every type $v$ taking an option of greatest utility $\sum_i x_i v_i - p$ with ties broken
toward the higher price, and $\mathrm{Rev}(F)$ is the supremum of $\int \max(p, 0)\, dF$ over
measurable incentive-compatible and individually rational mechanisms with allocations
$x(v) \in [0,1]^n$ and real payments $p(v)$.

Source: derived here. -/
theorem revenueApproximationComplexity_le_iff {C : ℝ≥0} :
    revenueApproximationComplexity n ε ≤ ⌊C⌋₊ ↔ IsEnoughMenuSize n ε C := by
  rw [revenueApproximationComplexity_le_natCast_iff, isEnoughMenuSize_floor_iff]

/-- **When the revenue approximation complexity is infinite.** For a number of items $n \ge 0$
and a loss $\varepsilon \in \mathbb{R}$, $C(n, \varepsilon) = \infty$ if and only if no real menu
size $C \ge 0$ is enough for $n$ items and loss $\varepsilon$. Here $C$ is enough when
$\max(1 - \varepsilon, 0) \cdot \mathrm{Rev}(F) \le \mathrm{Rev}_{\lfloor C \rfloor}(F)$ in
$[0, \infty]$, with $0 \cdot \infty = 0$, for every product $F$ of $n$ probability distributions
on $\mathbb{R}_{\ge 0}$; $\mathrm{Rev}_m(F)$ is the supremum of the expected price paid over
finite menus of at most $m$ outcomes $(x; p) \in [0,1]^n \times \mathbb{R}_{\ge 0}$ besides opting
out, every type $v$ taking an option of greatest utility $\sum_i x_i v_i - p$ with ties broken
toward the higher price, $\mathrm{Rev}(F)$ is the supremum of $\int \max(p, 0)\, dF$ over
measurable incentive-compatible and individually rational mechanisms with allocations
$x(v) \in [0,1]^n$ and real payments $p(v)$, and $C(n, \varepsilon)$ is the least integer
$m \ge 0$ that is enough, or $\infty$ if there is none.

Source: derived here. -/
theorem revenueApproximationComplexity_eq_top_iff :
    revenueApproximationComplexity n ε = ⊤ ↔ ∀ C : ℝ≥0, ¬IsEnoughMenuSize n ε C := by
  refine ⟨fun h C hC => ?_, fun h => iInf₂_eq_top.mpr fun m hm => (h m hm).elim⟩
  have := revenueApproximationComplexity_le_iff.mpr hC
  rw [h, top_le_iff] at this
  exact ENat.natCast_ne_top _ this

/-- **The revenue approximation complexity is the least menu size that is enough.** For a number
of items $n \ge 0$ and a loss $\varepsilon \in \mathbb{R}$ with $C(n, \varepsilon) < \infty$, the
integer $C(n, \varepsilon) \ge 0$ is the least real $C \ge 0$ that is enough for $n$ items and
loss $\varepsilon$: $\max(1 - \varepsilon, 0) \cdot \mathrm{Rev}(F) \le
\mathrm{Rev}_{\lfloor C \rfloor}(F)$ in $[0, \infty]$, with $0 \cdot \infty = 0$, for every
product $F$ of $n$ probability distributions on $\mathbb{R}_{\ge 0}$. Here $C(n, \varepsilon)$ is
the least integer $m \ge 0$ that is enough, or $\infty$ if there is none, $\mathrm{Rev}_m(F)$ is
the supremum of the expected price paid over finite menus of at most $m$ outcomes
$(x; p) \in [0,1]^n \times \mathbb{R}_{\ge 0}$ besides opting out, every type $v$ taking an option
of greatest utility $\sum_i x_i v_i - p$ with ties broken toward the higher price, and
$\mathrm{Rev}(F)$ is the supremum of $\int \max(p, 0)\, dF$ over measurable incentive-compatible
and individually rational mechanisms with allocations $x(v) \in [0,1]^n$ and real payments
$p(v)$.

Source: derived here. -/
theorem isLeast_revenueApproximationComplexity (h : revenueApproximationComplexity n ε ≠ ⊤) :
    IsLeast {C : ℝ≥0 | IsEnoughMenuSize n ε C}
      ((revenueApproximationComplexity n ε).toNat : ℝ≥0) := by
  have hk := ENat.natCast_toNat h
  refine ⟨(revenueApproximationComplexity_le_natCast_iff _).mp hk.ge, fun C hC => ?_⟩
  have h' := revenueApproximationComplexity_le_iff.mpr hC
  rw [← hk, Nat.cast_le] at h'
  exact (Nat.cast_le.mpr h').trans (Nat.floor_le zero_le)

end MathlibExt.GameTheory.MechanismDesign.MenuSizeRevenue
