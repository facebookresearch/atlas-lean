# Unit 2: tables and approximation guarantees (weeks 4–6)

[Course page](README.md) · [status of every name used here](status.md)

This unit contrasts an exact algorithm whose cost is small only relative to numeric values with
approximation algorithms whose guarantees hold on every input. It ends with the first
guarantee students prove from scratch, for packing bundles of goods.

## Week 4: pseudopolynomial tables

**Prerequisite:** weeks 1–3. **Reading:** [DPV] §6.4; [WS] §3.1, Definition 3.2.
**Objective:** read an exact cost theorem, relate it to the binary length of the input, and say
precisely what it does not imply.

### Notes

Zero-one knapsack takes items with natural weights `wᵢ` and values `vᵢ` and a capacity `W`; a
selection is a set of item positions of total weight at most `W`. The capacity-indexed table
`Cslib.Algorithms.Lean.TimeM.Knapsack.solve` fills one row per item and one cell per capacity
`0, …, W`, reading only the previous row (so each item is used at most once, including
zero-weight items), and then reconstructs a selection.

- [`solve_correct`](../../../blueprint/roadmap/ComputerScience/dynamic-programming/zero-one-knapsack-problem/solve-correct.md):
  the returned set is feasible, the reported value is its value, and every feasible set has
  value at most the reported value. This is an exact-solution guarantee.
- [`solve_time`](../../../blueprint/roadmap/ComputerScience/dynamic-programming/zero-one-knapsack-problem/solve-time.md):
  the declared cost is **exactly** `n(W + 1) + n`, one unit per table cell and one per row
  inspected during reconstruction. Because it is an equality it is also a lower bound for this
  implementation under this cost model.

Two different sizes appear here. `solve` takes the **decoded** input, a list of items and a
capacity, and its count is a function of `n` and the number `W`. The **input length** is the
number of bits of the encoded word that represents that input; the capacity is written in binary,
with about `log₂ W` bits, so the count can be exponential in the input length. [WS] Definition 3.2
calls such an algorithm *pseudopolynomial*.

The exact subset-sum algorithm `Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum` keeps a
sorted list of reachable sums instead of a dense row. It has an upper bound
[`exactSubsetSum_time_le_numeric`](../../../blueprint/roadmap/ComputerScience/dynamic-programming/subset-sum/exact-subset-sum-time-le-numeric.md),
at most `1 + n + (7n + 1)·min(t + 1, Σ + 1)` selected events, and a matching-kind lower bound on
one family,
[`exactSubsetSum_time_ge_powers_of_two`](../../../blueprint/roadmap/ComputerScience/dynamic-programming/subset-sum/exact-subset-sum-time-ge-powers-of-two.md):
on the numbers `1, 2, …, 2ⁿ⁻¹` with target `2ⁿ − 1` it records at least `2ⁿ − 1` events. That
input word has `L = n² + 4n + 1` bits. At `n = 4`, the target `15` and items `[1, 2, 4, 8]`
occupy 33 bits; `SubsetSumVerifyTests` checks the actual encoder. Thus this lower bound grows as
`2^Θ(√L)`, faster than
any polynomial in `L`. It does not give a bound of `2^Ω(L)`. The next family, for a different
algorithm and encoding, does.

### Worked proof: one item, capacity `2ᵏ`

**Claim.** Encode a knapsack instance as the canonical pair (capacity, list of (weight, value)
pairs). For the single item `(1, 1)` and capacity `2ᵏ` the word has `2k + 12` bits, while the
table records `2ᵏ + 2` events. No polynomial in the word length bounds the count.

*Proof.* The capacity is a self-delimited numeral of `k + 1` bits: `2k + 3` bits (week 1). The
list holds one pair; the pair `(1, 1)` is the self-delimited numeral `110` followed by the
numeral `1`, four bits, and as a list element it is self-delimited again: `2·4 + 1 = 9` bits.
In total `2k + 3 + 9 = 2k + 12`. By `solve_time` with `n = 1` and `W = 2ᵏ`, the count is
`1·(2ᵏ + 1) + 1 = 2ᵏ + 2`. If `p` were a polynomial of degree `d` with `2ᵏ + 2 ≤ p(2k + 12)`
for all `k`, then `2ᵏ/(2k + 12)ᵈ` would stay bounded, but it tends to infinity. ∎

This is a statement about **this implementation and this cost model**. It is not a lower bound
for knapsack, and no time lower bound for SUBSET-SUM follows: another algorithm may do better
(week 10 gives one for approximate answers), and whether any exact polynomial algorithm exists is
the open question of week 15.

### Exercises

1. **Compute.** (a) One item of weight 0 and value 7, capacity 0. (b) Items
   `(3, 4), (4, 5), (5, 7), (2, 3)` as (weight, value) with capacity 8. Give the optimum and the
   exact event count.

   *Solution.* (a) The table has one row with one cell; the zero-weight item fits, the optimum
   is 7, and the count is `1·1 + 1 = 2`. (b) Numbering items from `0`, the optimum is 11, from
   items 0 and 2 (weight exactly 8); the count is `4·9 + 4 = 40`. Brute force over all 16
   subsets agrees.

2. **Refute.** "The table runs in `O(nW)` time, so knapsack is solvable in polynomial time."

   *Solution.* With `n = 1` and `W = 2ᵏ`, the **exact** count is `2ᵏ + 2` on a word of `2k + 12`
   bits. An upper bound polynomial in the numeric capacity `W` is not an upper bound polynomial
   in the bit length of the input.

3. **Prove.** If `W ≤ n^c` for a fixed `c`, the count is polynomial in the input length.

   *Solution.* `n(W + 1) + n ≤ n(n^c + 2)`, and the input word has at least `n` bits (each item
   block is nonempty), so the count is at most `L(L^c + 2)` for input length `L`. Bounded numeric data make the dense table polynomial; nothing else changes.

## Week 5: minimization, maximization and charging

**Prerequisite:** weeks 1–2. **Reading:** [WS] §1.1.
**Objective:** state guarantees in cross-multiplied form, and prove one by charging.

### Notes

An instance has feasible solutions with nonnegative values and an optimum `OPT`. Under the
convention of [WS] §1.1
([approximation ratios](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)):

- **minimization**, `α ≥ 1`: the output costs at most `α · OPT`;
- **maximization**, `0 < α ≤ 1`: the output has value at least `α · OPT`.

State guarantees in multiplied form, `cost ≤ α · OPT` or `value ≥ α · OPT`. A ratio such as
`ALG/OPT` is meaningful only when the benchmark is positive, for example along a tight family of
instances; when `OPT = 0` it is undefined, but `cost ≤ 2 · OPT` still says something: the output
costs 0. The benchmark ranges over **every**
feasible solution; no optimal solution needs to be computed or even exhibited.

The edge-scan vertex cover `Cslib.Algorithms.Lean.TimeM.approxVertexCover` reads an explicit
list of vertex pairs once, and whenever neither endpoint of the current pair is in the cover it
adds both. The list presents a finite simple graph `G` when every listed pair is an edge
(`hsound`) and every edge is listed in at least one orientation (`hcomplete`).

- [`approxVertexCover_two_approximation`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/vertex-cover-2-approximation/approx-vertex-cover-two-approximation.md):
  the output is a vertex cover of `G` and its size is at most `2 τ(G)`, where `τ(G)` is
  Mathlib's vertex cover number (a minimum over all covers).
- [`approxVertexCover_matching`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/vertex-cover-2-approximation/approx-vertex-cover-matching.md):
  the pairs taken are pairwise vertex-disjoint, every listed pair meets one of them, and the
  cover is exactly their endpoints, `2 × (number taken)` vertices.
- [`approxVertexCover_time`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/vertex-cover-2-approximation/approx-vertex-cover-time.md):
  the declared cost is the list length, one unit per listed pair.

The cost theorem and the objective theorem are separate; neither is used to prove the other.

### Worked proof: the factor 2

Let `A` be the pairs taken and `C` the output. By the matching theorem the pairs of `A` share no
endpoint and `|C| = 2|A|`. Every listed pair meets a pair of `A`, and every edge of `G` is
listed, so `C` covers `G`. Now let `S` be **any** vertex cover. Each pair of `A` is an edge, so
`S` contains one of its endpoints; the pairs are vertex-disjoint, so these endpoints are
distinct. Hence `|S| ≥ |A|` and `|C| = 2|A| ≤ 2|S|`. Taking `S` of minimum size gives
`|C| ≤ 2 τ(G)`. ∎

### Exercises

1. **Compute.** Run the scan on: one edge; the empty list; the path `(0,1), (1,2), (2,3)`; the
   same path listed `(1,2), (0,1), (2,3)`; the triangle. Compare with `τ`.

   *Solution.* One edge: cover of size 2, `τ = 1`. Empty: size 0, `τ = 0` (and `0 ≤ 2·0`). Path
   in order: pairs `(0,1)` and `(2,3)` are taken, size 4, `τ = 2` (`{1, 2}`): the factor 2 is
   attained. Middle pair first: `(1,2)` is taken and covers both other pairs, size 2, optimal.
   Triangle: one pair is taken, size 2, `τ = 2`. `VertexCoverTests` checks the path case and its count
   of 3 listed pairs.

2. **Refute.** "The scan is optimal up to an additive constant." "`2 · |C| ≤ τ(G)`." "A
   2-approximation for vertex cover gives a 1/2-approximation for independent set."

   *Solution.* On `m` disjoint edges listed in any order the scan returns `2m` vertices and
   `τ = m`: the gap grows without bound. On one edge `2·2 > 1`, so the reversed inequality
   fails. Complements of covers are independent sets, but on `m` disjoint edges the scan's cover
   is every vertex, its complement is empty, and an independent set of size `m` exists: a factor
   on covers transfers to no factor on their complements.

3. **Prove.** For a maximization problem with nonnegative values, on an instance with
   `OPT = 0` every feasible output satisfies `ALG ≥ α · OPT`.

   *Solution.* `α · 0 = 0 ≤ ALG` because values are nonnegative. The guarantee carries content
   only when `OPT > 0`, which is also when a ratio would be defined.

## Week 6: greedy set packing

**Prerequisite:** week 5. **Reading:** [AGN] Figure 11.1 and Lemma 11.10, pp. 274–275.
**Objective:** prove a √m guarantee by charging every competing bundle to an earlier winner.

### Notes

There are `m ≥ 1` goods. The input is a finite list of bundles `(Sᵢ, vᵢ)`, each `Sᵢ` a nonempty
set of goods and `vᵢ ≥ 0` a given value. A **packing** is a set of list positions whose bundles
are pairwise disjoint. The greedy rule ranks positions by `vᵢ / √|Sᵢ|`, highest first, breaking
ties by list position, and accepts each bundle that is disjoint from all bundles already
accepted. An implementation compares `vᵢ² · |Sⱼ|` with `vⱼ² · |Sᵢ|`, which orders nonnegative
values the same way and needs no square roots.

The values are data. The course uses only the allocation bound of [AGN] Lemma 11.10, not the
payments or the incentive property of Theorem 11.8; those belong to the
[mechanism-design page](../../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/the-los-greedy-mechanism-is-truthful-and-m-approximate.md).
The Lean statements of this week are in `GreedySetPacking` and `GreedySetPackingSingletons` (see
[status](status.md)).

### Worked proof: every packing has value at most √m times the greedy value

Let `G` be the accepted positions; they form a packing by construction. Fix **any** packing `O`.
For `j ∈ O` let `c(j)` be the first accepted position, in greedy order, whose bundle meets `Sⱼ`.

- `c(j)` exists and does not come after `j` in greedy order. If `j` was accepted, no earlier
  accepted bundle meets `Sⱼ` (else `j` would have been rejected) and `Sⱼ` meets itself because
  it is nonempty, so `c(j) = j`. If `j` was rejected, some accepted bundle before `j` met `Sⱼ`.
- Hence `vⱼ / √|Sⱼ| ≤ v_{c(j)} / √|S_{c(j)}|`.

Fix an accepted `i` and let `Oᵢ = {j ∈ O : c(j) = i}`. Then

```
Σ_{j∈Oᵢ} vⱼ ≤ (vᵢ/√|Sᵢ|) Σ_{j∈Oᵢ} √|Sⱼ|              (ranking)
            ≤ (vᵢ/√|Sᵢ|) √|Oᵢ| √(Σ_{j∈Oᵢ} |Sⱼ|)       (Cauchy–Schwarz)
            ≤ (vᵢ/√|Sᵢ|) √|Sᵢ| √m = √m · vᵢ.
```

The last line uses two facts. The bundles in `Oᵢ` are pairwise disjoint and each meets `Sᵢ`, so
they meet `Sᵢ` in distinct goods and `|Oᵢ| ≤ |Sᵢ|`. Being disjoint subsets of the `m` goods,
their sizes sum to at most `m`. Every `j ∈ O` lies in exactly one `Oᵢ`, so summing over `i ∈ G`
gives `Σ_{j∈O} vⱼ ≤ √m Σ_{i∈G} vᵢ`. ∎

No optimal packing and no charging map was assumed; `c` is defined from the run. Stopping one
step earlier gives a sharper bound: before using `Σ_{j∈Oᵢ} |Sⱼ| ≤ m`, the same chain shows
`(Σ_{j∈O} vⱼ)² ≤ (Σ_{j∈O} |Sⱼ|) · (Σ_{i∈G} vᵢ)²`, and the `√m` bound follows because the bundles of
a packing use at most `m` goods.

### Exercises

1. **Compute.** Goods `{a, b}`. Bundles `{a}` and `{b}` of value 1 each and `{a, b}` of value
   `v`. Find the greedy output for `v = 3/2` and for `v = 1`, and compare with the best packing.

   *Solution.* Scores (squared): `1, 1, v²/2`. For `v = 3/2`, `9/8 > 1`, so the union is taken
   first and blocks both singletons: greedy value `3/2`, best packing 2, and
   `2 ≤ √2 · 3/2 ≈ 2.12`. For `v = 1` the union scores `1/2` and comes last: greedy takes both
   singletons, value 2, optimal. As `v` decreases to `√2` from above, the ratio tends to `√2`,
   so the bound is tight for `m = 2`.

   *Tied input.* Four goods; the bundle of all four with value 4 and the singleton `{0}` with
   value 2 have equal keys (`16/4 = 4/1`). Listed bundle first, greedy takes the bundle (value 4,
   optimal); listed singleton first, it takes the singleton and blocks the bundle (value 2). The
   second case meets the bound with equality: `4 = √4 · 2`.

2. **Refute.** "Ranking by value per good, `vᵢ/|Sᵢ|`, gives the same guarantee." "Disjoint
   inputs can fool the greedy rule."

   *Solution.* Four goods; the bundle of all four with value 4 and the singleton `{0}` with value
   `11/10`. Per-good ranking takes the singleton (`1.1 > 1`) and blocks the big bundle: value
   `1.1` against 4, worse than `√4 = 2`. The square-root rule takes the big bundle (`4²/4 = 4 >
   1.21`). On four goods with the big bundle at value 3 and three singletons at `6/5`, the two
   rules return different packings (3 versus `18/5`), so the rules really differ. If all bundles
   are pairwise disjoint, every bundle is accepted, which is optimal.

3. **Prove.** If every bid asks for a single good and every bid value is nonnegative, greedy
   is optimal. Does the claim survive a negative bid?

   *Solution.* Bids on different goods never conflict. A packing can take at most one bid per
   good; greedy takes a highest-valued bid for each requested good. Since those values are
   nonnegative, skipping a requested good cannot improve the total. Without that assumption,
   greedy accepts a sole bid worth `−1`, while the empty packing is worth `0`.
