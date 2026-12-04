# Week 12. Set and offer prices

**Status:** library theorems; all three parts have checked exercises, in [`lean/Pricing.lean`](lean/Pricing.lean) (known demands, posted prices) and [`lean/VirtualPricing.lean`](lean/VirtualPricing.lean) (virtual pricing).

**Objectives.** Distinguish three pricing problems: known demands with unlimited supply (revenue against every price vector, for a variant of the Balcan–Blum algorithm), one unit-demand buyer with independent regular values (revenue against optimal item pricing), and sequential posted prices for one item (welfare against the expected maximum). For each, name the comparator and the factor, and say what the guarantee is *not* about.

**Prerequisites.** Weeks 2, 4 and 11; independence, expectation, one-variable integration. Declarations: `MeasureTheory.Measure.pi`, `MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism`, `ProbabilityTheory.single_threshold_prophet_inequality`, `ProbabilityTheory.single_threshold_prophet_two_prize_sharpness`.

**Reading.** BB §2 and §3, Thm. 3.1; CHK (arXiv:0808.1671v1) §2 and §3.1, Lemmas 5–13, Thm. 14; Lucier §2 and Thm. 3.1; CS364A Lecture 6.

## Known demands: the random cut

Each customer wants one item or two distinct items (duplicates allowed) and buys at a nonnegative item-price vector exactly when the bundle price is at most its value, ties buying. A uniform random cut puts each vertex on the priced side with probability `1/2`; vertices off the side get price `0`, and each priced vertex gets the best single-item price for the customers local to it (singletons there, edges leaving the side). The library's algorithm then scores both orientations of the cut on the whole market and returns the one with higher revenue, `S` on a tie. That orientation step is a variant of the algorithm behind BB Thm. 3.1, not the paper's exact procedure, and the factor-four bound is proved for this variant: every nonnegative price vector `q`, optimal or not, earns at most four times its expected revenue. This is a revenue bound for known values: it is not a welfare bound and not a truthful mechanism for reported values.

**Library results** (namespace `MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing`): `MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing.bestPrice`, `MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing.itemRevenue_le_bestPrice`, `MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing.chosenPrices`, `MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing.expectedRevenue`, `MathlibExt.GameTheory.MechanismDesign.GraphVertexPricing.revenue_le_four_mul_expectedRevenue`.

## Sequential posted prices

The item is offered in a fixed order at a price `p` fixed before any bid; the first bidder whose bid lies in the acceptance set (between `(p, ∞)` and `[p, ∞)`) buys at `p`. The offer does not depend on the bidder's own bid, so the mechanism is DSIC and IR for both tie decisions. With independent nonnegative integrable values and `p = E[max]/2`, expected *welfare* is at least `p`, and the factor `1/2` is sharp. Revenue is `p` times the sale probability, so it is **at most** `p`. Unlike welfare, revenue need not reach `p`: for one bidder equally likely to value the item at `0` or `4`, the threshold is `1` and expected revenue is `1/2`.

**Library results** (namespace `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice`): `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.mechanism_isDSIC`, `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.mechanism_isIndividuallyRational`, `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.welfare_eq_singleThresholdReward`, `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.expected_welfare_ge_half_expected_max`, `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.half_is_sharp`, `MathlibExt.GameTheory.MechanismDesign.SequentialPostedPrice.revenue_eq`.

## One unit-demand buyer: virtual pricing

CHK Thm. 14: one unit-demand buyer, independent item values, each regular (nondecreasing virtual valuation `φᵢ(t) = t − (1 − Fᵢ(t))/fᵢ(t)`), the buyer taking an item of largest nonnegative utility, buying at equality, with utility ties broken for the seller. Post every item at the inverse virtual valuation `rᵢ(ν)` of one common *virtual* price `ν = max(0, ν₁/₂)`, where `ν₁/₂` leaves the buyer without an item with probability one half. Then the expected revenue is at least one third of the revenue of every real item-price vector, in particular of optimal item pricing. The general regular case is covered, not only identical distributions. The proof compares any pricing with the "copies" auction and bounds virtual surplus and the no-sale probability (Lemmas 5–13); it does not pass through a welfare bound.

The printed statement is *conditional* on the existence of `ν₁/₂`. Keep three statements apart:

- **As printed.** If some `ν₁/₂` satisfies `χ(r(ν₁/₂)) = 1/2`, the prices `r(max(0, ν₁/₂))` are a 3-approximation.
- **Strictly increasing virtual valuations, nonempty item set.** Then `ν ↦ χ(r(ν))` is continuous, `ν₁/₂` exists, and the printed theorem holds outright.
- **Regular, nonempty item set, possibly with a flat piece.** If some `φᵢ` is constant on an interval, the least inverse `r` jumps across it and `χ(r(ν))` may jump over `1/2`; when it does, no `ν₁/₂` exists and the printed theorem is vacuous (a flat piece does not always cause this). For every regular instance with at least one item, a generalized inverse chooses cutoffs, inside a flat piece where needed, with no-sale probability exactly `1/2`, and those cutoffs (clamped at virtual price `0`) are a 3-approximation. That extends the printed statement.

Both existence statements need a nonempty item set: with no items nothing is ever sold, `χ = 1` and the revenue is `0`, so no cutoff has `χ = 1/2`.

The library's regime (`RegularValues`): each value has a bounded support `[aᵢ, bᵢ]` with `aᵢ < bᵢ`, a density integrable on the support, positive on the open interior and of total mass one, and a virtual valuation nondecreasing on the interior; nothing is assumed at the endpoints, where the density may vanish or jump (as for `F(t) = t²` on `[0, 1]`); the joint law is the product `Measure.pi` of the value laws. Unbounded supports, discrete laws and the paper's algorithmic questions (computing `ν₁/₂` or the prices) are outside it. The reserve price `rᵢ(ν)` is the infimum of the interior points with virtual value at least `ν`, and `max(ν, bᵢ)` when there is none; that upper cutoff can be the top of the support, where the sale probability is zero.

**Library results** (namespace `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing`):

- model: `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.Chooses`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.expectedRevenue`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.noSaleProb`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.reservePrice`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.IsVirtualCutoff`;
- printed form: `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.chk_theorem14` (the paper's nonnegativity premise is carried but unused), `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.expectedRevenue_le_three_mul_reservePrice`;
- strict case: `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.exists_noSaleProb_reservePrice_eq_half`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.exists_half_and_three_mul_of_strictMono`;
- generalized cutoff: `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.exists_cutoff_noSaleProb_eq_half`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.expectedRevenue_le_three_mul_of_cutoff_half`, `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.exists_isVirtualCutoff_three_mul`;
- proof steps: `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.expectedRevenue_le_copies` (Lemma 5), `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.mul_one_sub_noSaleProb_le` (Lemma 7), `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.noSaleProb_mul_sum_le` (Lemma 8), `MathlibExt.GameTheory.MechanismDesign.UnitDemandPricing.RegularValues.noSaleProb_eq_prod` (independence).

## Exercises

**12.1 (compute).** Items `0, 1, 2`; customers: two on `{0, 1}` with value `3`, one on `{2}` with value `2`, one on `{1, 2}` with value `1`, one on `{0}` with value `0`. For the cut `{0}` give the local values at `0`, its price, both orientations and the returned prices; then the expected revenue over all eight cuts.

*Solution.* Local values at `0` are `[3, 3, 0]`, price `3`; the complement orientation earns more, and the returned prices are `(0, 3, 2)` with revenue `8`. The cuts earn `2, 8, 8, 3, 3, 8, 8, 2`; the expectation is `21/4`. The zero-value customer buys at price `0` and pays `0`. Checked: `ex12_1_cut`, `ex12_1_expected`, `ex12_1_zero_price`.

**12.2 (prove).** Apply the factor four (for the library's orientation variant) to the price vector `(3/2, 3/2, 2)`; prove the posted-price mechanism at price `3` is DSIC for both tie decisions.

*Solution.* That vector earns `8 ≤ 4 · 21/4`. DSIC from `mechanism_isDSIC` with `(3, ∞) ⊆ A ⊆ [3, ∞)`. Checked: `ex12_2_factor_four`, `ex12_2_dsic`.

**12.3 (refute).** Give one item 31 singleton customers, ordered by values `1, 1/2, …, 1/31`. Does the random-cut algorithm also approximate optimal welfare within four? Then show that the tie decision of a posted price can change welfare but not revenue, and that a price read from the bidder's own report need not be truthful.

*Solution.* The price `1/k` sells to exactly `k` customers and earns `1`. The first maximizing candidate is `1`, so either cut returns price `1` and serves only the first customer: welfare `1`. At price zero everyone buys, yielding welfare `1 + 1/2 + … + 1/31 > 4`. Thus even **expected** welfare fails the putative factor-four bound, though the revenue guarantee holds. For bids `3, 5` at price `3`, buying at equality gives welfare `3`, strict acceptance `5`, and revenue is `3` either way. Charging half the own bid for sure service rewards bidding `0`. Checked: `ex12_3_not_welfare`, `ex12_3_tie_decides_welfare`, `ex12_3_own_report`.

**12.4 (compute).** Two items with independent values uniform on `[1, 3]`. Find the virtual valuation, `ν₁/₂`, the CHK prices, their no-sale probability and revenue, and the bound Theorem 14 gives. Warm-up by hand: one item uniform on `[0, 1]`.

*Solution.* `φ(t) = 2t − 3`, so `r(ν) = (ν + 3)/2` for `ν ∈ (−1, 3)`. At a common price `c`, `χ = ((c − 1)/2)²`; `χ = 1/2` at `c = 1 + √2`, which is `r(2√2 − 1)`, so `ν₁/₂ = 2√2 − 1 > 0`. Revenue `(1 + √2)(1 − 1/2) = (1 + √2)/2 ≈ 1.21`, and every real price vector earns at most `3(1 + √2)/2`; the strict-case theorem finds `ν₁/₂` without the computation. Checked: `virtual_u13`, `reservePrice_u13`, `noSaleProb_half`, `expectedRevenue_half`, `chk_on_u13`, `strict_on_u13` in `VirtualPricing.lean`. Warm-up: `φ(t) = 2t − 1`, `ν₁/₂ = 0`, price `1/2`, revenue `1/4`, which is optimal for one item (hand solution; the library's tests check it).

**12.5 (refute).** (a) Take the density `1/t²` on `[1, 2]` and `1/4` on `(2, 4]`. Show the law is regular, that no `ν₁/₂` exists, and find a cutoff with no-sale probability `1/2`. (b) Take the density `1/4` on `[0, 1]` and `3/4` on `(1, 2]`, and find `ν₁/₂`. (c) Let both items be worth the same uniform draw and compute the no-sale probability at prices `(1/2, 1/2)`.

*Solution.* (a) `F(t) = 1 − 1/t` on `[1, 2]`, so `φ = 0` there, and `φ(t) = 2t − 4` on `[2, 4]`: nondecreasing with a flat piece. For `ν ≤ 0`, `r(ν) = 1` and `χ = 0`; for `0 < ν < 4`, `r(ν) = (ν + 4)/2` and `χ = 1/2 + ν/8 > 1/2`; for `ν ≥ 4` nothing sells. No `ν₁/₂`. The cutoff `2`, the right end of the flat piece, posts virtual price `0` with `χ = F(2) = 1/2`, earns `1`, and the generalized theorem bounds every real price by `3`. Checked: `flatValues`, `flat_no_half`, `flat_generalized`, `flat_exists`. (b) `φ(t) = 2t − 4` on `[0, 1]` and `2t − 2` on `(1, 2]`, jumping at `1`; `ν₁/₂ = 2/3`, `r = 4/3`, `F(4/3) = 1/4 + (1/3)(3/4) = 1/2`. A discontinuous density is still regular (hand solution; the library's tests check it). (c) `χ = P(v < 1/2) = 1/2`, not the product `1/4`: the product step `noSaleProb_eq_prod` needs independence (hand solution; the library's tests check it).

Next: [week 13](13-benchmarks-and-oracle-hardness.md).
