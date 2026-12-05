# Week 13. Name the adversary

**Status:** library theorems; all exercises checked in [`lean/Benchmarks.lean`](lean/Benchmarks.lean).

**Objectives.** Define the digital-goods benchmarks `F` and `F⁽²⁾` and compute them over all real prices. Distinguish a prior-free guarantee (pointwise against a benchmark) from a prior-independent one (one mechanism, compared under each prior with the best mechanism of a class for that prior). Prove the normalized-benchmark transfer and show its converse fails. Identify a run on which class-wide exact demand requires exponentially many distinct value queries.

**Prerequisites.** Weeks 2, 3 and 12. Declarations: `Cslib.Query.BundleQuery.eval_eq_of_agree`, `Cslib.Query.BundleQuery.queries`, `MathlibExt.GameTheory.MechanismDesign.BundleRepresentation.card_nonempty_bundles`.

**Reading.** AGT §13.4, Defs. 13.32–13.34; HJL §2, Defs. 2–4 and Prop. 1; AGT §11.5.1, Lemma 11.23 and Exercise 11.3.

## Lesson

Posting one price `p` to every bidder of a digital good sells to every bid `≥ p`. `F⁽ᵏ⁾` is the maximum of zero (the option not to sell) and the revenues of prices with at least `k` buyers. When positive, it is attained at a bid. With signed bids this distinction matters: at bids `(−1, −1)`, selling both copies at `−1` earns `−2`, while `F⁽²⁾ = 0`. A benchmark is *normalized* for a prior family and a mechanism class if under each prior its expectation dominates every mechanism in the class. Then a pointwise `β`-approximation is prior-independent. `F` is normalized for single posted prices; `F⁽²⁾` is not, and a rule optimal for a prior concentrated on an easy profile can fail completely on another profile.

Fix `2k` goods with `k ≥ 1`, each priced at `2`. Under `baseVal(S) = 2|S|`, every bundle has utility zero. Increasing the value of one hidden `k`-bundle by one makes it the unique maximizer and preserves normalization and monotonicity. A deterministic adaptive algorithm must return exact demand for **every** valuation in that class. If it does not query the hidden bundle on `baseVal`, it sees the same answers after the increase and must return that bundle. It can return only one bundle, so it must query at least `choose(2k, k) − 1 ≥ 2^k − 1` distinct bundles on the base run. Considering all nonempty bundles gives a second lower bound of `2^m − 2` on `m` goods.

The price vector matters. At zero prices, returning the full bundle without asking any questions is correct for every monotone valuation. Even for an algorithm correct at **all** prices, the lower bound counts queries at the all-`2` prices, not at every price. It says nothing about randomized algorithms or approximate demand.

**Library results.**

- `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.benchmark`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.F2`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.isGreatest_benchmark`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.priceRevenue_le_benchmark`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.benchmark_eq_of`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.F2_fin_two`.
- `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.IsPriorFreeApprox`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.IsNormalized`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.IsPriorIndependentApprox`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.IsPriorFreeApprox.isPriorIndependentApprox`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.benchmark_one_isNormalized`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.benchmark_two_not_isNormalized`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.priceRevenue_one_isPriorIndependentApprox_point_mass`, `MathlibExt.GameTheory.MechanismDesign.DigitalGoods.not_isPriorFreeApprox_priceRevenue_one`.
- `Cslib.Query.BundleQuery.isDemand_hiddenVal_iff`, `Cslib.Query.BundleQuery.mem_queries_or_eq_eval`, `Cslib.Query.BundleQuery.choose_sub_one_le_card_queries`, `Cslib.Query.BundleQuery.choose_sub_one_le_countQueries`, `Cslib.Query.BundleQuery.two_pow_sub_one_le_card_queries`, `Cslib.Query.BundleQuery.five_le_card_queries_four`, `Cslib.Query.BundleQuery.choose_sub_one_le_card_queries_of_priced`.

## Exercises

**13.1 (compute).** Bids `(9, 4, 4)`: compute `F⁽²⁾` and welfare; explain why the price `9` does not count.

*Solution.* Price `4` sells three copies: `F⁽²⁾ = 12`, against welfare `17`. Price `9` sells one copy, fewer than two. Checked: `ex13_1_F2`.

**13.2 (prove).** Apply the transfer to any prior-free approximation of `F`; instantiate the query lower bound at `k = 3` and `k = 2`.

*Solution.* `IsPriorFreeApprox.isPriorIndependentApprox` with `benchmark_one_isNormalized`. On the base run at uniform price `2`, the central-binomial bound gives **at least** `choose(6, 3) − 1 = 19` distinct queries at `k = 3`, and **at least** `5` at `k = 2`. Neither number is an exact query count. Checked: `ex13_2_transfer`, `ex13_2_queries`.

**13.3 (refute).** Show that `F⁽²⁾` is not normalized for single prices, and that the converse of the transfer fails.

*Solution.* Under the point mass on `(10, 0)` the price `10` earns `10` while `F⁽²⁾ = 0`. Posting `1` is optimal for the point mass on `(1, 1)`, yet earns nothing on `(1/2, 1/2)` where `F⁽²⁾ = 1`. Checked: `ex13_3_converse_fails`.

Next: [week 14](14-capstone-and-frontier.md).
