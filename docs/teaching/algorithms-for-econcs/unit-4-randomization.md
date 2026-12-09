# Unit 4: randomization, tails and derandomization (weeks 11–14)

[Course page](README.md) · [status of every name used here](status.md)

Random algorithms promise something about an average over their coins. This unit computes such
averages exactly on finite sample spaces, separates them from worst-case and high-probability
statements, turns an average into a deterministic certificate, and finishes with the better of
two roundings for MAX SAT.

Throughout, a **weighted graph** is a finite simple graph (no loops, at most one edge between two
vertices) with a weight `w_e ≥ 0` on each edge. Parallel edges of a multigraph can be merged by
adding their weights, which changes no cut weight. Vertices are numbered from `0`. A **cut** is an assignment `x` of a bit to each vertex;
it cuts `{a, b}` when `x_a ≠ x_b`, and its weight is the total weight of cut edges. `OPT` is the
maximum cut weight.

## Week 11: random assignments and expectation

**Prerequisite:** week 5 and elementary probability. **Reading:** [WS] §5.1, Theorem 5.3,
pp. 107–108.
**Objective:** compute an expected objective by linearity, and say exactly which independence it
uses.

### Notes

Choose every vertex's bit independently and uniformly: the uniform distribution on all `2^|V|`
assignments. Let `Z` be the cut weight. **Linearity of expectation** gives
`E[Z] = Σ_e w_e · P(e is cut)` for any joint distribution of the bits; it needs no independence.
(Its measure-theoretic form is Mathlib's `MeasureTheory.integral_finsetSum`.) Independence enters
only through each edge separately: the two endpoints of an edge are distinct vertices with
independent fair bits, so they differ with probability `1/2`.

The repository has the unweighted count:
[`Cslib.Algorithms.Lean.MaxCut.sum_cutCount`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/max-cut-the-random-cut-and-local-search/sum-cut-count.md)
says that for a finite simple graph, summed over all `2^|V|` assignments, the number of cut edges
([`cutCount`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/max-cut-the-random-cut-and-local-search/cut-count.md),
using [`cutsEdge`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/max-cut-the-random-cut-and-local-search/cuts-edge.md))
is `2^(|V|−1) · |E|`. Dividing by `2^|V|` when `|V| ≥ 1` gives an average of `|E|/2`. The
weighted version taught here is in `MaxCutConditional` and `MaxCutConditionalProbability` (see
[status](status.md)).

### Worked proof: half the total weight in expectation

`E[Z] = Σ_e w_e · 1/2 = (1/2) Σ_e w_e`. Every cut has weight at most `Σ_e w_e` because weights
are nonnegative, so `OPT ≤ Σ_e w_e` and `E[Z] ≥ OPT/2`. ∎

This is an **expected-objective** guarantee: it says nothing about one run. Assignments giving
every vertex the same bit cut nothing.

### Exercises

1. **Compute.** One edge of weight 5; the graph with three vertices and no edges; the triangle
   with unit weights.

   *Solution.* `E[Z] = 5/2` and `OPT = 5`; `E[Z] = 0 = OPT`; `E[Z] = 3/2` and `OPT = 2` (an odd
   cycle cannot have all edges cut). On the triangle the eight assignments cut
   `0, 2, 2, 2, 2, 2, 2, 0` edges, total 12 `= 2² · 3`, as `sum_cutCount` says (the triangle example in `MaxCutTests` checks this instance).

2. **Refute.** "If every vertex's bit is fair, each edge is cut with probability 1/2."

   *Solution.* Flip one fair coin and give its value to every vertex. Each vertex is fair, but no
   edge is ever cut, so `E[Z] = 0`. Fair marginals are not enough; the endpoints of each edge
   must be independent (pairwise independence suffices for this proof). Linearity itself was
   still valid: it computed `0` correctly.

3. **Prove.** For a graph with `|V| ≥ 1`, the average of `cutCount` over all assignments is
   `|E|/2`.

   *Solution.* By `sum_cutCount` the sum is `2^(|V|−1) |E|`, and there are `2^|V|` assignments;
   `2^(|V|−1)/2^|V| = 1/2` when `|V| ≥ 1`. (With `|V| = 0`, Lean's truncated `0 − 1 = 0` makes
   the formula read `1 · |E|`, which is still correct because there are no edges.)

## Week 12: tails and the probabilistic method

**Prerequisite:** week 11. **Reading:** [H] Theorem 2; [WS] §5.1.
**Objective:** separate worst-case, expected and high-probability statements, and use the right
hypotheses for each.

### Notes

**Probabilistic method.** A random variable on a finite sample space takes a value at least its
mean at some outcome of positive probability; otherwise every such outcome would lie below the
mean and so would the mean. Week 11 computed `E[Z] = (1/2) Σ w` exactly, so a cut of weight at
least `(1/2) Σ w` exists, and hence one of weight at least `OPT/2` for nonnegative weights.
Knowing only `E[Z] ≥ OPT/2` would certify existence of a cut **at least** `OPT/2`, not that a cut
attains exactly `OPT/2`, nor that one reaches the stronger benchmark `(1/2) Σ w`. This argument
does not tell us how to find the cut; week 13 does.

**Independent repetitions.** Run the random cut `k > 0` times with independent coins. For any
event `B` of one run, the probability that every run lands in `B` is `P(B)^k`: that is what
independence of the runs means. For the unit triangle, one run cuts nothing with probability
`1/4`, so all `k` runs cut nothing with probability `(1/4)^k`.

**Concentration of averages.**
[`MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le`](../../../blueprint/roadmap/Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
states Hoeffding's inequality for averages: for real random variables `Z₁, …, Zₙ` under a
probability measure, **independent** (`iIndepFun`), almost-everywhere measurable, and almost
surely in `[a, b]`, and for `t ≥ 0`,
`P(|avg Zᵢ − avg E[Zᵢ]| ≥ t)` is at most `2 exp(−2 n t² / (b − a)²)`. For `n ≥ 1` and `a < b`,
this improves on the trivial upper bound of `1` exactly when `2 n t² / (b − a)² > ln 2`.
For cut weights put `W = Σ w`. On a probability space, let the `k ≥ 1`
runs be measurable and independent, let each have mean `W/2`, and assume all edge weights are
nonnegative. For `W > 0` and `t ≥ 0`, the probability that **all** runs score at most `W/2 − t`
is at most `exp(−2kt²/W²)`. The two-sided bound for their average is
`P(|avg Zᵢ − W/2| ≥ t) ≤ 2 exp(−2kt²/W²)`. Uniform independent vertex bits give each run
the required mean; independence between runs alone does not. Independent runs that always
return a constant assignment cut nothing. At `W = 0`, every cut has weight zero and Lean's
one-sided bound reads `1` under its division-by-zero convention.

| Statement | About | Holds for the random cut of a triangle |
|---|---|---|
| worst case | every run | weight ≥ 0 only (the all-equal runs cut nothing) |
| expectation | the mean | `3/2` |
| high probability | most runs, or the best of many | the best of `k` independent runs is 0 with probability `(1/4)^k` |

### Worked proof: a run at least the mean exists

Let `Ω` be finite with probabilities `p(ω) ≥ 0` summing to 1, and suppose `Z(ω) < E[Z]` for
every `ω` with `p(ω) > 0`. Some `ω` has `p(ω) > 0`, since the weights sum to 1. Then
`p(ω) Z(ω) ≤ p(ω) E[Z]` for every `ω`, with strict inequality where `p(ω) > 0`, so
`E[Z] = Σ p(ω) Z(ω) < Σ p(ω) E[Z] = E[Z]`, a contradiction. ∎ Outcomes of probability 0 must be
excluded: a value attained only on a null set proves nothing. The Lean statement
`exists_pos_mean_le` is this argument for an arbitrary finite law; for the uniform law on
cuts, `exists_le_condAvg`, `condAvg_none`, and `avg_cutWeight` give a cut of weight at least `(1/2) Σ w`.

### Exercises

1. **Compute.** The Hoeffding bound for `n = 2`, `[a, b] = [0, 1]`, `t = 1/2`. For the triangle,
   the probability that a uniform cut is empty.

   *Solution.* `2 exp(−2·2·(1/4)) = 2/e ≈ 0.736`. Two of the eight assignments are empty: `1/4`.

2. **Refute.** "Averages of fair bits concentrate, whatever their dependence." "A positive mean
   guarantees a positive worst case."

   *Solution.* Let `Z₂ = Z₁` be copies of one fair bit. The average is `Z₁`, and
   `|Z₁ − 1/2| = 1/2` always, so the probability is `1 > 2/e`: the independence hypothesis is
   needed. For the second, let `X = 0` with probability `1/100` and `X = 100` otherwise: mean 99,
   minimum 0. The probabilistic method only promises an outcome at least 99, here the atom at 100.

3. **Prove.** For `k > 0` independent fair runs on a graph with nonnegative weights,
   `Σ w > 0` and `t ≥ 0`, the probability that every run has weight at most `(1/2) Σ w − t` is at
   most `exp(−2 k t² / (Σ w)²)`.

   *Solution.* Each run has mean `(1/2) Σ w` (week 11) and weight in `[0, Σ w]`. If every run is
   at most `(1/2) Σ w − t`, so is their average, which is then at least `t` below its mean.
   Hoeffding's inequality for the average of `k` independent variables with range `Σ w` bounds
   that one-sided event by `exp(−2 k t² / (Σ w)²)`. The case `Σ w = 0` is separate: every cut
   then has weight 0, so the event has probability 1 at `t = 0` and 0 for `t > 0`. (The Lean
   statement covers it too, reading the bound as `exp 0 = 1` by the convention `x / 0 = 0`.)

## Week 13: derandomization by conditional expectations

**Prerequisite:** weeks 11–12. **Reading:** [WS] §5.2, pp. 108–110, and Exercise 5.2,
pp. 135–136.
**Objective:** turn the averaging argument into a deterministic certificate, and compute the
conditional expectations it needs.

### Notes

Fix the vertex bits one at a time. Given a **prefix** (bits chosen for some vertices, the rest
fair and independent), the conditional expected cut weight is

```
E[Z | prefix] = Σ_{e decided} w_e · [e cut] + Σ_{e not decided} w_e / 2,
```

where an edge is decided when both endpoints are fixed. An undecided edge has a fair endpoint
that is independent of everything fixed, so it is cut with conditional probability `1/2`; the
formula then follows by linearity. Joint independence of the **edge** indicators is neither used
nor true (exercise 2). The [blueprint page](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/semidefinite-rounding-for-two-variable-csps/method-of-conditional-expectations.md)
states the method for finite product spaces, and the
[weighted-cut page](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/semidefinite-rounding-for-two-variable-csps/derandomized-max-cut-half.md)
states the deterministic `1/2` guarantee; both are planned pages, and the Lean development of
this week is in `MaxCutConditional` and `MaxCutConditionalProbability`. [WS] §5.2 applies the
method to MAX SAT; this course
applies it to cuts.

### Worked proof: the completed assignment is at least the mean

For a prefix `π` and the next vertex `v`, the bit of `v` is fair and independent of the rest,
so `E[Z | π] = (E[Z | π, v = 0] + E[Z | π, v = 1]) / 2`. The larger of two numbers is at least
their average, so choosing the bit with the larger conditional expectation never decreases it.
Starting from `E[Z | empty prefix] = E[Z] = (1/2)Σ w` and fixing every vertex, the final value
`E[Z | all fixed]` is the weight of the completed cut, and it is at least `(1/2) Σ w ≥ OPT/2` for nonnegative edge weights. ∎

The trace is nondecreasing for **any** order, but it certifies the returned cut by this argument
only when the order visits every vertex. On a single edge of weight 5, the empty order leaves
the score at `5/2`; defaulting both free bits to false returns a cut of weight 0. Visiting both
vertices gives scores `5/2, 5/2, 5` and cut weight 5. `CutCertificate.check` recomputes the
weight of the supplied assignment; it does not validate the recorded trace.

### Exercises

1. **Compute.** The unit triangle on vertices 0, 1, 2. Score the empty prefix, the prefix
   `x₀ = 0`, both extensions of it, and both completions of the better one (assignments are
   written `x₀x₁x₂`).

   *Solution.* Empty: `3/2`. `x₀ = 0`: no edge is decided, `3/2`. `00`: edge 01 is decided and
   uncut, `0 + 1/2 + 1/2 = 1`. `01`: edge 01 is cut, `1 + 1/2 + 1/2 = 2`; choose `01`. Both `010`
   and `011` cut exactly two edges and certify 2, which is `OPT`. The certificate is not always
   optimal: on the path `0 − 2 − 3 − 1`, fixing vertices in the order `0, 1, 2, 3` with ties to
   `0` returns `0010`, which cuts 2 of the 3 edges, while the path is bipartite and has a cut of
   weight 3.

2. **Refute.** "The three edge indicators of the triangle are independent, each cut with
   probability 1/2."

   *Solution.* Each is cut with probability `1/2`. For edges 01 and 12, exactly the assignments
   `010` and `101` cut both, so the joint probability is `2/8 = (1/2)²`. Relabeling vertices
   gives the same count for the other two pairs. All three are never cut together (an odd cycle), so the joint probability is
   `0 ≠ 1/8`. Also, two of the eight assignments cut nothing: the random cut has a zero cut in
   its support.

3. **Prove.** Generalize [WS] Exercise 5.2(b) from unit weights: the rule "put vertex `k` on the side opposite to
   the larger **weight** of its edges to vertices already placed" is the conditional-expectation
   rule.

   *Solution.* Fixing `x_k` decides exactly the edges from `k` to vertices already placed; every
   other undecided edge contributes `w/2` whichever bit is chosen. Putting `k` on side `1`
   rather than side `0` therefore changes the conditional expectation by the weight to placed
   neighbours on side `0` minus the weight to those on side `1`. Maximizing the conditional
   expectation is choosing the side opposite the heavier group (break ties the same way). With
   unit weights this compares numbers of placed neighbours, as in [WS].

## Week 14: randomized rounding for MAX SAT

**Prerequisite:** weeks 7 and 11. **Reading:** [GW] Lemma 3.1 and Theorem 4.1; [WS] §§5.4–5.5,
pp. 111–116.
**Objective:** combine two rounding rules and prove the `3/4` guarantee clause by clause.

### Notes

Clauses have nonnegative weights `w_j` and use distinct variables (no variable twice in a
clause). Setting variable `i` true independently with probability `pᵢ` satisfies a clause `C`
with probability `1 − Π_{l ∈ C}(1 − P[l true])`
([`clauseSatProb_eq_sum_assignments`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/clause-sat-prob-eq-sum-assignments.md)
proves that this closed form is the probability, by summing over the assignments of the clause's
variables). The linear relaxation (LP) has variables `0 ≤ yᵢ ≤ 1` and `0 ≤ z_j ≤ 1` with
`z_j ≤ Σ_{i ∈ P_j} yᵢ + Σ_{i ∈ N_j} (1 − yᵢ)`; every truth assignment gives a feasible point with
objective its satisfied weight
([`lpFeasible_of_assignment`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/lp-feasible-of-assignment.md)).

All declarations are in `CSLibExt.Algorithms.Approximation.MaxSat`:

- [`roundingFactor_mul_le_clauseSatProb`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/rounding-factor-mul-le-clause-sat-prob.md)
  ([GW] Lemma 3.1): rounding with `p = y` satisfies a `k`-literal clause with probability at
  least `β_k z`, where `β_k = 1 − (1 − 1/k)^k`;
- [`clauseSatProb_half`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/clause-sat-prob-half.md):
  the fair assignment satisfies it with probability `α_k = 1 − 2^(−k)`;
- [`three_halves_le_johnson_add_roundingFactor`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/three-halves-le-johnson-add-rounding-fac.md):
  `α_k + β_k ≥ 3/2` for every `k ≥ 1`;
- [`three_quarters_le_max_expectedWeight`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/three-quarters-le-max-expected-weight.md)
  ([GW] Theorem 4.1): for any feasible `(y, z)`, the better of the two expected weights is at
  least `(3/4) Σ_j w_j z_j`;
- [`three_quarters_le_max_expectedWeight_of_optimal`](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/three-quarters-le-max-expected-weight-of.md):
  if `(y, z)` is optimal for (LP), the better expected weight is at least `3/4` of the weight
  satisfied by every truth assignment.

### Worked proof: the 3/4 guarantee

A clause with no literals is never satisfied, and the LP forces its `z_j ≤ 0`, so `z_j = 0` and
it contributes nothing to either side. Fix a clause `C_j` with `k ≥ 1` literals. Since `z_j ≤ 1`, the fair assignment satisfies it with
probability `α_k ≥ α_k z_j`, and rounding with probability at least `β_k z_j`. Their average is
at least `((α_k + β_k)/2) z_j ≥ (3/4) z_j`: for `k = 1` and `k = 2` the sum is exactly `3/2`
(`1/2 + 1` and `3/4 + 3/4`); for `k ≥ 3`, `α_k ≥ 7/8` and `β_k ≥ 1 − 1/e ≥ 5/8`. Multiply by
`w_j ≥ 0` and sum: the average of the two expected weights, and hence the larger one, is at least
`(3/4) Σ w_j z_j`. If `(y, z)` is optimal for (LP), then `Σ w_j z_j` is at least the satisfied
weight of every assignment, because each assignment is a feasible LP point. ∎

The guarantee is for the **better** of two **expected** weights. It is not a guarantee for the
rounding rule alone, nor for a single sample.

### Exercises

1. **Compute.** `x₀ ∨ x₁` with `p = 1/2` and with `p = 1/4`; `β₁, β₂, β₃`.

   *Solution.* `1 − (1/2)² = 3/4`; `1 − (3/4)² = 7/16`. `β₁ = 1`, `β₂ = 3/4`, `β₃ = 19/27`.

2. **Refute.** (a) "Rounding alone, on an optimal LP solution, gives 3/4." (b) "Each sample
   satisfies 3/4 of the optimum." (c) "The closed form works for `x₀ ∨ x₀`."

   *Solution.* (a) One clause `x₀ ∨ x₁ ∨ x₂`, `y = (1/3, 1/3, 1/3)`, `z = 1`: optimal (the LP value
   is at most 1), and rounding satisfies it with probability `19/27 < 3/4`; the fair assignment
   gives `7/8`. (b) The same rounding leaves the clause unsatisfied with probability `8/27`; a
   fair unit clause `x₀` has mean `1/2` and scores 0 on the false draw. (c) For `x₀ ∨ x₀` with
   `p = 1/2` the closed form gives `3/4`, but the clause is equivalent to `x₀` and is satisfied
   with probability `1/2`. The Lean definitions take distinct variables as a hypothesis for this
   reason.

3. **Prove.** `α_k + β_k = 3/2` for `k = 1, 2`.

   *Solution.* `α₁ + β₁ = 1/2 + (1 − 0) = 3/2`; `α₂ + β₂ = 3/4 + (1 − 1/4) = 3/2`.
