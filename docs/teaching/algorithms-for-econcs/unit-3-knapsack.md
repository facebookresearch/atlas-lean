# Unit 3: knapsack, from a fractional certificate to an approximation scheme (weeks 7–10)

[Course page](README.md) · [status of every name used here](status.md)

One problem, four algorithms: an exact fractional fill, a factor-2 integral rule, an exact table
indexed by profit, and a scheme that trades accuracy for time. Each week proves its own
guarantee; none of them is assumed. Besides the week-4 table and the rounding-loss lemma, the Lean
statements are in `KnapsackDensity`, `KnapsackDensityHalf`, `KnapsackDensityHalfTight`,
`KnapsackProfitDP` and `KnapsackFPTAS` (see [status](status.md)).

Throughout, items have natural weights `wᵢ` and natural values `vᵢ ≥ 0`, and the capacity is
`W`; items are numbered from `0`, as in the Lean files. Weeks 7 and 8 also assume `wᵢ > 0`, so
that the density `vᵢ / wᵢ` is defined; the tables of weeks 9 and 10 allow zero weights. An item
with `wᵢ > W` fits in no feasible selection; the **retained** items are those with `wᵢ ≤ W`. The
**density order** sorts the retained items by decreasing density, breaking ties by list
position. Lean uses Mathlib's `List.insertionSort` on the fitting positions. The fill is feasible
even at zero weights; the sorted optimality proof uses strictly positive weights.

## Week 7: fractional knapsack

**Prerequisite:** weeks 4–5. **Reading:** George B. Dantzig, [*Discrete-Variable Extremum
Problems*](https://doi.org/10.1287/opre.5.2.266), *Operations Research* 5(2), 266–288 (1957);
[R] §2.2, the fractional relaxation in the proof of Theorem 2.1, pp. 4–5.
**Objective:** prove optimality of a greedy fill with a dual certificate instead of assuming it.

### Notes

A **fractional selection** gives each retained item a fraction `xᵢ ∈ [0, 1]` with
`Σ wᵢ xᵢ ≤ W`; its value is `Σ vᵢ xᵢ`. The **fractional fill** walks the density order, takes
each item whole while it fits, takes the largest fraction of the first item that does not fit
(the **break item**), and stops. Every integral feasible selection uses only retained items, and
its indicator vector is a fractional selection, so the fractional optimum is at least the
integral optimum.

### Worked proof: the fill is optimal

Let `ρ` be the density of the break item, or `ρ = 0` if every retained item fits. Put
`zᵢ = max(0, vᵢ − ρ wᵢ)`. For every fractional selection `x`,

```
Σ vᵢ xᵢ ≤ Σ (zᵢ + ρ wᵢ) xᵢ ≤ Σ zᵢ + ρ Σ wᵢ xᵢ ≤ Σ zᵢ + ρ W,
```

using `vᵢ ≤ zᵢ + ρ wᵢ`, `0 ≤ xᵢ ≤ 1`, `zᵢ ≥ 0` and `ρ ≥ 0`. The fill attains the bound. Items
before the break item have density at least `ρ`, so `zᵢ = vᵢ − ρ wᵢ` and `xᵢ = 1`. The break
item has `zᵢ = 0`. Items after it have density at most `ρ`, so `zᵢ = 0`, and `xᵢ = 0`. When a
break item exists the capacity is used up, so the fill's value is
`Σ_{before}(zᵢ + ρwᵢ) + θ ρ w_b = Σ zᵢ + ρ W`. When none exists, `ρ = 0`, every retained item is
taken whole, and both sides equal `Σ vᵢ`. ∎

The certificate `(ρ, z)` is a feasible solution of the dual linear program, and the argument is
weak duality. It also shows that the tie order does not change the optimal value.

Two relaxations must be kept apart. The fill is optimal among fractional selections that put no
mass on discarded items. Against the original relaxation over **all** items it is optimal when
every item fits on its own. With an overweight item present the original relaxation can be
larger (exercise 2).

### Exercises

1. **Compute.** Items `(3, 5), (2, 3), (2, 3)` as (weight, value), capacity 4. Then the same items
   with capacity 0, items `(1, 1), (2, 2)` with capacity 5, and two items `(2, 2)` with capacity
   3.

   *Solution.* Densities `5/3, 3/2, 3/2`. Take item 0 (room 1), then half of item 1:
   value `5 + 3/2 = 13/2`, while the integral optimum is 6 (the two `(2, 3)` items). Capacity 0:
   every item is discarded, value 0. Capacity 5: everything fits, no break item, value 3. Ties:
   one whole item and half of the other, value 3 in either order; the certificate is `ρ = 1`,
   `z = 0`, bound `3`.

2. **Refute.** "Discarding overweight items does not change the fractional optimum."

   *Solution.* One item `(5, 10)`, capacity 4. Without discarding, `4/5` of it is worth 8; with
   discarding the fractional optimum is 0, which equals the integral optimum. The fractional
   problem is defined over retained items because week 8 needs the break item to fit on its
   own; both versions bound the integral optimum from above.

3. **Prove.** If all densities are equal to `ρ`, every fractional selection that fills the
   capacity is optimal.

   *Solution.* Here `z = 0` and the bound is `ρ W`; a selection with `Σ wᵢ xᵢ = W` has value
   `ρ Σ wᵢ xᵢ = ρ W`. The equality alone does not make a vector feasible: the conclusion of
   optimality also uses the premise that `x` is a fractional selection (`0 ≤ xᵢ ≤ 1` and zero
   mass on discarded items).

## Week 8: the integral density prefix

**Prerequisite:** week 7. **Reading:** [R] §2.2, Theorem 2.1; [WS] Exercise 3.1, p. 77.
**Objective:** prove the factor-2 guarantee from the fractional bound, and break it by dropping
either half of the rule.

### Notes

The rule: walk the density order and take items while they fit; stop at the first that does not
(the **prefix**). Separately find the most valuable retained item (the **best singleton**).
Return the more valuable of the two; with no retained items, return the empty selection. Both
candidates are feasible: the prefix by construction, the singleton because it is retained.

### Worked proof: twice the output is at least every feasible value

If no item overflows, the prefix is every retained item and is optimal. Otherwise let `b` be the
break item. The fractional fill takes the prefix and a fraction `θ < 1` of `b`, so by week 7

```
OPT ≤ OPT_frac = value(prefix) + θ v_b ≤ value(prefix) + value(best singleton) ≤ 2 · output.
```

The middle step needs `b` to be retained: `v_b` is then at most the best singleton. ∎

### Exercises

1. **Compute.** Items `(3, 5), (2, 3), (2, 3)` in this order, capacity 4.

   *Solution.* The prefix takes item 0, `(3, 5)`, and stops at item 1: value 5. The best
   singleton is item 0: value 5. The rule returns 5; the optimum is 6 (items 1 and 2), and
   `2·5 ≥ 13/2 ≥ 6`.
   The week-4 table returns 6 on the same items (the [capstone](../examples/EconCSCapstones.lean) runs both solvers).

2. **Refute.** "The prefix alone is a 1/2-approximation." "Preprocessing is a convenience."

   *Solution.* Items `(1, 2), (W, W)` with `W > 2` (so the first item has the higher density):
   the prefix takes item 0 and stops, value 2, while the optimum is `W`. The prefix alone fails
   the factor 2 once `2 · 2 < W`, that is for `W ≥ 5`; for `W = 3` and `W = 4` it is still within
   factor 2 on this instance. The loss is unbounded as `W` grows. The singleton half rescues
   it. Without discarding
   overweight items, take `(5, 100)` followed by four `(1, 1)` items, capacity 4. The density
   order starts with the item that never fits, so the prefix is empty, the best feasible
   singleton is worth 1, and the optimum is 4: `2·1 < 4`. With preprocessing the prefix takes the
   four unit items.

3. **Prove.** The factor 2 cannot be improved for this rule.

   *Solution.* For every `n ≥ 1`: capacity `2n`, items `(n + 1, n + 1), (n, n), (n, n)` in this
   order (all densities 1, ties by position). The prefix takes item 0 and stops: value `n + 1`,
   also the best singleton, so the rule returns `n + 1`. The optimum is `2n` (items 1 and 2).
   The ratio output/optimum is `(n + 1)/(2n) → 1/2`; equivalently optimum/output tends to 2, so
   no factor better than 2 holds.

## Week 9: a profit-indexed exact table

**Prerequisite:** weeks 4 and 7. **Reading:** [WS] §3.1, Algorithm 3.1 and Theorem 3.1,
pp. 65–66; [DPV] §6.4.
**Objective:** build an exact table whose size depends on total value instead of capacity, prove
it correct, and reconstruct a selection.

### Notes

Let `P = Σ vᵢ`. For `0 ≤ i ≤ n` and `0 ≤ q ≤ P`, let `m(i, q)` be the least weight of a selection
of positions among the first `i` with value exactly `q`, or `∞` if there is none. Then
`m(0, 0) = 0`, `m(0, q) = ∞` for `q > 0`, and

```
m(i, q) = min( m(i−1, q),  wᵢ + m(i−1, q − vᵢ) if q ≥ vᵢ ).
```

Here `∞ + w = ∞`, and the second option exists only when `q ≥ vᵢ`; every finite entry is the
weight of an actual selection, and `∞` marks an unreachable profit. The answer is the largest `q`
with `m(n, q) ≤ W`. To reconstruct, walk `i = n, …, 1`: if `m(i, q) = m(i−1, q)` skip item `i`,
otherwise include it and subtract `vᵢ` from `q`. The result is a set of **original positions**,
not only a value. (In this week's formulas items are numbered from 1, matching the row index
`i`; item `i` here is position `i − 1` in Lean.) This dense table is equivalent in purpose
to the list of nondominated (weight, value) pairs of [WS] Algorithm 3.1, but it is a different
algorithm and needs its own proof; renaming one as the other proves nothing.

### Worked proof: correctness and cost

*Correctness.* Induct on the number `i` of available items. At `i = 0`, only the empty selection
exists. A selection reaching profit `q` either omits item `i`, with weight at least `m(i−1, q)`,
or includes it. In the latter case `q ≥ vᵢ`, and its weight is at least `wᵢ + m(i−1, q − vᵢ)`.
Whenever a branch is reachable, the induction hypothesis supplies a selection attaining its
candidate weight. If neither branch is reachable, the new cell is `∞`. Otherwise its value is
the least of the reachable candidate weights. Because every row reads only the previous row,
no position is used twice. The answer
`q*` is the optimum: a feasible selection of value `q` has `m(n, q) ≤ W`, and conversely.

For the walk back, let `S` be the set of items included so far, all with index above `i`. The
invariant is: `m(i, q)` is finite, `q + v(S) = q*` and `m(i, q) + w(S) = m(n, q*)`. It holds at
`i = n` with `S` empty. If `m(i, q) = m(i−1, q)` the walk skips item `i` and nothing else
changes. Otherwise the minimum was attained only by the second option, so `q ≥ vᵢ` and
`m(i, q) = wᵢ + m(i−1, q − vᵢ)` with `m(i−1, q − vᵢ)` finite; including item `i` restores the
invariant at `i − 1`. At `i = 0`, finiteness forces `q = 0`, so `v(S) = q*` and
`w(S) = m(n, q*) ≤ W`.

*Cost.* Computing `P` takes `n` additions, the table has `(n + 1)(P + 1)` cells (row 0
included), each filled by a constant number of comparisons, additions and table accesses. In the
implementation the final scan reads the `P` positive-profit cells `1, …, P`, keeping `0` as its
default; it does not read cell `0`. The walk back takes `n` steps. A final pass reads the `n`
witness bits and emits one list cell per chosen position. The uniform instruction bound is
`14(n + 1)(P + 1) + 28n + 6`, including the initial load from the item list. Unlike `O(nP)`,
this expression still accounts for work when `P = 0`. The **bound** is independent of the numeric
capacity `W`; the actual count may change when a different witness is reconstructed or emitted.

The cost model uses separately indexed arrays. The table has a row directory and one array per
row. Reading `m(i, q)` uses the row index `i` and then the local column index `q`. The item
arrays, witness bits, and emitted list are separate from these rows. A bound on data values and
indices within each array is **not** a bound on the number of words in all arrays together.

For example, take one item of weight, profit, and value zero, with capacity zero. There are two
rows of one cell each. The weight, profit, and value arrays occupy three words, the table cells
two, the row directory two, and the witness vector one: eight words in total before counting any
output. Yet `B = (n + 1)(P + 1) + Σ wᵢ + Σ vᵢ + W` is just 2. Two bits suffice for each local
index here, but a single two-bit address cannot distinguish eight locations. `le_wordBound`
bounds the mathematical quantities of an instance. `solveCore_run_bounds` connects that bound
to the table the solver builds, its scan, and the profit and accumulated value at each row of
reconstruction. Week 10 relates
word widths to its framed input length for this separately indexed model, not for a flat memory
or a Turing machine. The exact profit table is pseudopolynomial in `P`, not polynomial in the
bit length of the values.

### Exercises

1. **Compute.** Items `(1, 2), (1, 3)`, capacity 5. Which profits are reachable? Then two items
   `(2, 3)` with capacity 2.

   *Solution.* Reachable profits 0, 2, 3, 5 (minimum weights 0, 1, 1, 2); profits 1 and 4 are
   unreachable, `m = ∞`, even though they lie between reachable ones. The answer is 5, both
   items. With two `(2, 3)` items and capacity 2 the answer is 3: the two items are different
   positions with equal data, and only one fits.

2. **Refute.** "Running the capacity table of week 4 on scaled profits is the scheme of week 10."

   *Solution.* Scaling changes values, not weights or capacity. The capacity table still records
   `n(W + 1) + n` events, exponential in the bit length of `W` (week 4). Only a table indexed by
   profit benefits from smaller profits.

3. **Prove.** The table never reports a value larger than the optimum.

   *Solution.* If `m(n, q) ≤ W` then by correctness some selection of value `q` has weight
   `m(n, q) ≤ W`, so it is feasible and `q ≤ OPT`.

## Week 10: a fully polynomial approximation scheme

**Prerequisite:** weeks 8–9. **Reading:** [WS] §3.1, Algorithm 3.2 and Theorem 3.5, pp. 67–68.
**Objective:** prove the `(1 − ε)` guarantee and the `O(n³/ε)` table size, and find the
hypotheses each step needs.

### Notes

The course takes a rational accuracy `0 < ε ≤ 1`; [WS] works with `0 < ε < 1`, which is a special
case, and at `ε = 1` the guarantee says only that the value is nonnegative. Discard overweight
items. If none remain, or all remaining values are
0, return the empty selection (the optimum is 0). Otherwise let `n` be the number of retained
items, `M > 0` their largest value, `μ = εM/n`, and `v'ᵢ = ⌊vᵢ/μ⌋ = ⌊n vᵢ / (εM)⌋`. Run the
week-9 table on weights `wᵢ` and values `v'ᵢ` and return its selection `S`, evaluated with the
original values. This is [WS] Algorithm 3.2, with `n` the number of **retained** items.

The Lean scheme differs in one parameter: it uses `N`, the number of **all** input items, so
`μ = εM/N`; an item that fits gets `v'ᵢ = ⌊N vᵢ b / (a M)⌋` for `ε = a/b` in lowest terms, and an
overweight item gets profit 0 instead of being removed. The proof below goes through with `N` in
place of `n` (now `|O| μ ≤ Nμ = εM`), the table size becomes `O(N³/ε)`, and the two versions can
round differently: for the items `(10, 100), (1, 1)`, capacity 5 and `ε = 1/2`, the retained item
gets `2` with `n = 1` but `4` with `N = 2`.

The repository already proves the additive rounding step for a **natural** divisor:
[`Cslib.Algorithms.Lean.TimeM.Knapsack.optVal_le_add_of_scaledOpt`](../../../blueprint/roadmap/ComputerScience/dynamic-programming/zero-one-knapsack-problem/profit-scaling-for-0-1-knapsack/opt-val-le-add-of-scaled-opt.md)
says that for `K > 0`, if no feasible set has larger rounded value `Σ ⌊vᵢ/K⌋` than `S`, then
`OPT ≤ value(S) + nK`. It is an additive loss for one rounding, not the scheme: the filter, the
choice of the divisor, the table and the cost are not in it.

### Worked proof: the guarantee and the size

*Guarantee.* On the nonzero branch, `ε > 0`, `n > 0` and `M > 0`. For each retained item,
`μ v'ᵢ ≤ vᵢ < μ(v'ᵢ + 1)`. The optimal selection `O` and the rounded optimum `S` use only
retained items. Since `S` maximizes the rounded total over all feasible selections,

```
value(S) ≥ μ Σ_{S} v'ᵢ ≥ μ Σ_{O} v'ᵢ ≥ Σ_{O} vᵢ − |O| μ ≥ OPT − nμ = OPT − εM ≥ (1 − ε) OPT.
```

The last step uses `M ≤ OPT`: the most valuable retained item is feasible on its own.

*Size.* Each `v'ᵢ ≤ M/μ = n/ε`, so `P' = Σ v'ᵢ ≤ n²/ε`, and the table has
`(n + 1)(P' + 1) = O(n³/ε)` cells; with the `O(N)` filter on all `N` input items the operation
count is `O(N + n³/ε)` in the word-RAM model of week 9. With `N` in place of `n`, as in the Lean
scheme, `sum_scaledProfit_le` gives two bounds when `M > 0`: `P' ≤ N⌊Nb/a⌋` in the naturals and `P' ≤ N²/ε` in the rationals. The table has `O(N³/ε)` cells in the course range. ∎

That count is what [WS] Theorem 3.5 bounds, and it is polynomial in `n` and `1/ε` ([WS]
Definition 3.4). For the implementation the rounding uses integer division with numerator
`N vᵢ b` and denominator `a M`. Let `L` be the length of the encoded input. The rounding products
and the numeric bound `B` for the rounded profit table are below `2^L` (`approx_operands_lt`).
That arithmetic statement alone is not a bound on a run. `approx_run_width_lt` bounds each
intermediate maximum and gives `RunWithin` for the loaded arrays and the profits `roundAll`
computes. This covers table entries and candidates, scan results, reconstruction indices and
running values. When `M = 0` the scheme returns early without running that
table. Week 9 addresses a cell by its row and its index within that row. Fitting the numerical
operands and each local index in `L` bits does not make a pair of indices, or an address in a flat
memory containing all the arrays, a single `L`-bit number. Counting all `N` items
(overweight items get rounded profit 0), the instruction count is at most `106 N³/ε + 1` for
`0 < ε ≤ 1`, hence at most `106 L³/ε + 1`. The input convention matters: the count starts from
the decoded input (the accuracy as a numerator and a denominator, the capacity, and the item list,
which the algorithm loads into arrays). The encoded length `L` only parameterizes the bound; the
cost of parsing a bit stream into that input is not counted, and a bound in bit operations of a
Turing machine is not claimed. The accuracy stores the magnitude of the numerator and the denominator, so outside the course range opposite accuracies have identical encodings. The accuracy is framed, and each item in the week-4 encoding is
framed, but the list has no terminator or item count. The decoder needs the end of the input.
For example, at `ε = 1/2` and capacity `1`, the empty-list input `11111010110110` is a strict
prefix of the input with one item `(1, 1)`: the latter appends `111110110`.

### Exercises

1. **Compute.** `ε = 1/2`, capacity 10, items `(3, 50), (4, 60), (5, 70), (2, 33), (6, 85)`.

   *Solution.* `n = 5`, `M = 85`, `μ = 8.5`; scaled values `5, 7, 8, 3, 10`, total `33 ≤ n²/ε = 50`.
   The table returns items 1 and 4 (scaled value 17, weight 10), true value 145. The optimum is
   153 (items 0, 2 and 3, scaled value 16). The loss 8 is within `εOPT = 76.5`: rounding changed
   the choice, within the guarantee.

2. **Refute.** (a) "Use the natural divisor `⌊εM/n⌋`." (b) "Take `M` over all items." (c)
   "Scaling also shrinks the capacity."

   *Solution.* (a) Three `(1, 1)` items, capacity 2, `ε = 1/2`: `εM/n = 1/6` and its floor is 0.
   In Lean `x / 0 = 0`, so every rounded value is 0 and the empty selection is rounded-optimal,
   value 0 against an optimum of 2; `optVal_le_add_of_scaledOpt` requires `0 < K` for
   this reason. The exact scheme, with `μ = 1/6 < 1`, enlarges the values (`v' = 6` each) and
   stays correct, but its table is larger than the unscaled one: `P' = 18` against `P = 3`.
   When `μ < 1` one may as well run the week-9 table on the original values, whose size
   `P ≤ nM < n²/ε` is already within the bound; `M` is always the largest value among the
   **retained** items. (b) Items `(10, 100), (1, 1)`,
   capacity 5, `ε = 1/2`: with `M = 100`, `μ = 25` and the only feasible item rounds to 0, so the
   empty selection is rounded-optimal and worth `0 < (1 − ε) · 1`. With the filter, `M = 1` and
   the item is returned. (c) Weights and capacity are unchanged; see week 9, exercise 2.

3. **Prove.** If `εM/n ≥ 1`, then using the natural divisor `K = ⌊εM/n⌋` and
   `optVal_le_add_of_scaledOpt` also gives the `(1 − ε)` guarantee.

   *Solution.* `K ≥ 1` and `nK ≤ εM ≤ ε·OPT`, so `OPT ≤ value(S) + nK ≤ value(S) + ε OPT`. The
   rounded value of each retained item is at most `M/K ≤ 2n/ε`, because `⌊x⌋ ≥ x/2` for
   `x ≥ 1`. Thus the table has at most `(n + 1)(1 + 2n²/ε)` cells. In the course range
   `n ≥ 1` and `0 < ε ≤ 1`, the count is at most `6n³/ε`. The Lean table-shape proof counts all input positions, assigning profit zero to overweight items; for the filtered version apply it to the retained list. This is a cell count, not a time bound for that variant.
