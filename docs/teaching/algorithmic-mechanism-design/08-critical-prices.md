# Week 8. Price the actual greedy rule (capstone I)

**Status:** library theorems; all exercises checked in [`lean/Capstone.lean`](lean/Capstone.lean), Part I.

**Objectives.** Compute the critical price of a greedy winner from the greedy run with that bidder removed. Prove that strict comparisons with the price decide winning and losing, that equality follows the fixed priority, that thresholds are nested, and that the auction is truthful over requests and bids. Recompute the offer instead of charging displaced welfare.

**Prerequisites.** Weeks 5–7. Declarations: `MathlibExt.GameTheory.MechanismDesign.SingleMinded.criticalPrice`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.utility_le_truthful`, `Cslib.GameTheory.SingleMinded.winners`, `Cslib.GameTheory.SingleMinded.scanOrder_erase`.

**Reading.** LOS §§9–10 (Def. 10.1); AGT Fig. 11.1, Thm. 11.8.

## Lesson

Fix a priority list with no repeated bidders and a bidder `i` in that list. Erase `i` and rerun the scan. The *blockers* of a candidate request `S` are the winners of this run whose requests intersect `S`; a higher-ranked request rejected in the removal run does not set the price. A report `(S, b)` wins exactly when its score beats every blocker, using the fixed priority on ties.

For nonempty `S`, let `M` be the maximum of **zero and all the blocker scores**. The critical price is `M · √|S|`. A nonnegative bid strictly below it loses, and a bid strictly above it wins. At the price, `i` wins exactly when it precedes every blocker with score `M`. If the only blocker scores `−1`, then `M = 0`: no blocker attains `M`, and zero wins even with later priority. If `i` occurs twice, erasing one entry leaves the other, so this is no longer a run without `i`. The truthfulness theorem assumes a participating bidder, a duplicate-free list, nonempty true and reported requests, and nonnegative true and reported values.

LOS Def. 10.1 is printed for the density score `b/|S|`; derive the square-root specialization rather than copying its multiplier.

**Library results.** The auction declarations live in `Cslib.GameTheory.SingleMinded`; the last line gives the abstract threshold calculation.

- `Cslib.GameTheory.SingleMinded.blockers`, `Cslib.GameTheory.SingleMinded.losPrice`, `Cslib.GameTheory.SingleMinded.losPayment`, `Cslib.GameTheory.SingleMinded.losUtility`.
- `Cslib.GameTheory.SingleMinded.mem_winners_update_iff`: winning against the executed blockers.
- `Cslib.GameTheory.SingleMinded.losPrice_eq_criticalPrice`: the removal-run price is the critical bid.
- `Cslib.GameTheory.SingleMinded.mem_winners_of_losPrice_lt`, `Cslib.GameTheory.SingleMinded.notMem_winners_of_lt_losPrice`, `Cslib.GameTheory.SingleMinded.losPrice_mem_winners_iff`.
- `Cslib.GameTheory.SingleMinded.bidMonotone_losWins`, `Cslib.GameTheory.SingleMinded.bundleMonotone_losWins`, `Cslib.GameTheory.SingleMinded.losPrice_le_losPrice`.
- `Cslib.GameTheory.SingleMinded.losUtility_le_truthful`, `Cslib.GameTheory.SingleMinded.losUtility_truthful_nonneg`, `Cslib.GameTheory.SingleMinded.losPayment_le_bid`.
- `MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker.sInf_thresholdSet`, `MathlibExt.GameTheory.MechanismDesign.SingleMindedBlocker.price_mem_thresholdSet_iff`: the infimum and the tie condition for a positive request size.

## The market

Goods `a, b`; priority whole bundle first; bids `6` on `{a, b}`, `4` on `{a}`, `4` on `{b}`.

**8.1 (compute).** Find the winners, the welfare of the outcome, the optimum, the removal run, the blockers and the price.

*Solution.* `36 > 16 · 2`, so the whole bundle ranks first and wins alone: welfare `6`. The singletons together give the optimum `8`, and indeed `8 ≤ √2 · 6`. Without the bundle both singletons win; both meet `{a, b}`, with score `4`, so the price is `4√2`, not the displaced welfare `8`. Checked: `whole_outranks_single`, `winners_eq`, `allocation_eq`, `greedyWelfare_eq`, `optWelfare_eq`, `singletons_optimal`, `opt_le_sqrt_two_mul_greedy`, `winners_erase`, `blockers_eq`, `losPrice_eq`, `losPayment_eq`.

**8.2 (prove).** Show that bidding exactly `4√2` wins under this priority and loses under the reversed one; that `5` loses and `7` wins at the same price; that the truthful utility `6 − 4√2` is positive and beats underbidding; that reporting `{a}` alone wins `{a}` at price `4` for utility `−4`; and that no nonempty request paired with a nonnegative bid gives higher utility than the truthful report.

*Solution.* `losPrice_mem_winners_iff` reduces equality to the priority; `5 < 4√2 < 6 < 7` because `5/4 < √2 < 3/2`. Underbidding gives `0`. The request `{a}` has one blocker of score `4`, so price `4·√1`, and `{a}` is worth `0` to a bidder needing `{a, b}`. The last claim is `losUtility_le_truthful`. Checked: `wins_at_price`, `loses_at_price_reversed`, `loses_at_five`, `wins_at_seven`, `truthful_utility`, `underbid_utility`, `losPrice_single`, `shrink_utility`, `no_profitable_report`.

**8.3 (refute).** Show that copying the density multiplier of LOS Def. 10.1 overcharges: the same blockers have density `4`, and `4 · |{a, b}| = 8` exceeds the winner's value `6`.

*Solution.* Computed from the library's `blockers` with the density score; the square-root price stays below `6`. Checked: `density_multiplier_overcharges`. A second refutation, that a later accepted rival rather than the first raw overlap can set the price, is pinned by the library's own tests for `losPrice`.

Next: [week 9](09-exact-knapsack.md).
