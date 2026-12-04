# Week 6. Execute the greedy allocation

**Status:** library theorems; all exercises checked in [`lean/Greedy.lean`](lean/Greedy.lean).

**Objectives.** Run the Lehmann–O'Callaghan–Shoham scan: sort by decreasing `b/√|S|` with a priority fixed before any report, accept exactly the requests disjoint from all earlier winners. Prove feasibility by an invariant on the used goods. Extract the blocking winner of a rejection from the executed scan. Compare scores exactly by cross-multiplication, without square roots.

**Prerequisites.** Weeks 1, 2 and 5. Declarations: `List.insertionSort`, `Cslib.GameTheory.SingleMinded.IsFeasible`, `MathlibExt.GameTheory.MechanismDesign.SingleMinded.value`.

**Reading.** LOS §§5 and 7; AGT §11.2, Fig. 11.1.

## Lesson

Bidders are the entries of a list `order`; position is the tie priority. For nonempty requests the key `b·|b|/|S|` orders bidders exactly as `b/√|S|`, and comparing two keys is the integer comparison `bᵢ|bᵢ|·|Sⱼ| ≤ bⱼ|bⱼ|·|Sᵢ|` for encoded rational bids. The scan order is a stable insertion sort. The auction starts with no goods allocated: a bidder wins if its request avoids the goods taken by earlier winners. The more general `scanFrom req used` also excludes goods in its initial set `used`, so even its first bidder can be rejected. In the auction, a rejected bidder is blocked by an earlier winner that shares a good and ranks at least as high; that winner need not be the highest-scoring one. An empty request makes the economic score undefined. Lean's division by zero gives it key `0`, and the scan can accept it; the comparison by cross-multiplication and the economic welfare guarantee require nonempty requests.

The ordered winners are also the result of the library's generic greedy set-packing scan with the signed `rankKey`. For bidders in index order and nonnegative bids, their *set* is exactly `greedyPacking`. With bids `−3` and `1` on the same good, squaring the bids would instead select the negative bidder. For an arbitrary priority list the ordered equivalence uses positions in that list, so even repeated bidder identifiers keep their original tie priority.

**Library results** (namespace `Cslib.GameTheory.SingleMinded`).

- `Cslib.GameTheory.SingleMinded.rankKey`, `Cslib.GameTheory.SingleMinded.rankKey_le_rankKey_iff_mul`, `Cslib.GameTheory.SingleMinded.rankKey_le_rankKey_iff_score`.
- `Cslib.GameTheory.SingleMinded.scanOrder`, `Cslib.GameTheory.SingleMinded.scanOrder_stable`, `Cslib.GameTheory.SingleMinded.scanFrom`, `Cslib.GameTheory.SingleMinded.winners`.
- `Cslib.GameTheory.SingleMinded.winners_eq_map_greedyByList`, `Cslib.GameTheory.SingleMinded.winners_finRange_toFinset_eq_greedyPacking`: the ordered generic scan, and the nonnegative-bid specialization for bidders in index order.
- `Cslib.GameTheory.SingleMinded.winners_pairwise_disjoint`, `Cslib.GameTheory.SingleMinded.isFeasible_winners`: feasibility.
- `Cslib.GameTheory.SingleMinded.mem_scanFrom_append_cons_iff`: prefix decisions.
- `Cslib.GameTheory.SingleMinded.exists_blocker`, `Cslib.GameTheory.SingleMinded.firstBlocker_spec`, `Cslib.GameTheory.SingleMinded.blocker_outranks`.
- `Cslib.GameTheory.SingleMinded.scanOrder_erase`, `Cslib.GameTheory.SingleMinded.winners_erase_update`: the run without a bidder.

## Exercises

**6.1 (compute).** Four goods; requests `{0,1}`, `{1,2}`, `{3}` with bids `3`, `4`, `1`. Give the keys, the scan order, the winners, the greedy welfare and the optimum. Then compare `4` on `{a}` with `7` on `{a, b, c}` under the square-root score and under density.

*Solution.* Keys `9/2`, `8`, `1`; order `1, 0, 2`; bidder `1` wins, bidder `0` meets it at good `1`, bidder `2` wins. Welfare `5`, which is also the optimum. Keys `16` and `49/3`: the square-root score accepts the three-good request; density `7/3 < 4` would accept `{a}`. Checked: `ex6_1_scan`, `ex6_1_sqrt_not_density`.

**6.2 (prove).** Prove that the rejected bidder of 6.1 has a winning blocker that outranks it, and that the winners are feasible.

*Solution.* `blocker_outranks` and `isFeasible_winners`. Checked: `ex6_2_blocker`, `ex6_2_blocker_is_one`, `ex6_2_feasible`.

**6.3 (refute).** Show that the highest total bid need not win.

*Solution.* `9` on four goods has key `81/4`; `5` on one good has key `25`, ranks first and blocks it. Checked: `ex6_3_highest_bid_loses`.

Next: [week 7](07-approximation-and-tightness.md).
