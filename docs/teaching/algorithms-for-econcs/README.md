# Algorithms for EconCS: approximation, randomization and complexity

A fifteen-week course for students who will meet allocation, packing and assignment problems in
economics and computation. Every unit asks one question: **what exactly has been guaranteed?**
A guarantee compares the objective of a feasible output with a mathematical benchmark. A cost
theorem counts the steps of one algorithm, under a named cost model, on an encoded input.
Neither implies the other, and the course keeps them apart on every page.

The data are items, clauses, bundles, weights and graphs. Values are given numbers. Payments,
private information and truthfulness belong to a game-theory course and are not treated here.

## Entry and outcomes

**Entry:** discrete mathematics (induction, sets, counting), a first algorithms course
(sorting, graph search, big-O), elementary probability (finite sample spaces, expectation) and
the ability to read a short proof. No proof-assistant experience is needed; the Lean material
is read, run and modified, not written from scratch.

By the end, a student can

1. state an input encoding and measure input length in bits;
2. tell a verifier from a solver and a reduction from an algorithm;
3. prove a worst-case approximation guarantee by a charging or dual-certificate argument;
4. separate an expected-value guarantee from a high-probability one and from a worst case;
5. derandomize a finite averaging argument into a certificate; and
6. read a Lean statement and say which of the five guarantee types below it proves.

## Five kinds of guarantee

| Kind | Quantifiers | Example in this course |
|---|---|---|
| Exact solution | for every input, the output is feasible and optimal | the capacity-indexed knapsack table (week 4) |
| Approximation | for every input, the output is feasible and within a factor of the benchmark | the edge-scan vertex cover (week 5), set packing (week 6) |
| Expected objective | for every input, the mean over the algorithm's coins is within a factor | the uniform random cut (week 11), the better of two expected weights for MAX SAT (week 14) |
| Tail probability | for every input, a bad deviation has small probability | Hoeffding's inequality for independent repetitions (week 12) |
| Resource bound | for every encoded input of a stated length, a named cost is bounded | the dense-table count (week 4), the edge-scan count (week 5) |

The rows answer different questions. Some implications hold: an exact solution is an
approximation with factor 1, and a bound that holds on every run also holds for the expectation
under any probability law. The converses fail: an expected-objective or tail guarantee does not in
general give a guarantee for each run, and no quality theorem, of any kind, bounds a running
time by itself. The capstone (week 15) asks students to classify every theorem they used.

## Schedule

| Week | Unit | Topic | Read in the blueprint |
|---|---|---|---|
| 1 | [Encodings](unit-1-encodings-certificates-reductions.md#week-1-words-inputs-and-succinct-descriptions) | words, inputs, succinct descriptions | [self-delimiting form](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/delimit.md), [framed length bound](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/cook-levin/conversions-between-bit-string-encodings/size-bounds-for-the-canonical-framed-codecs/list-nat-encode-length-le.md) |
| 2 | [Certificates](unit-1-encodings-certificates-reductions.md#week-2-resources-and-certificates) | resources and certificates | [canonical polynomial time](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md), [NP](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md), [declared cost is not a class](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/polynomial-time-in-a-cost-annotated-programming/exists-decides-in-declared-poly-time.md) |
| 3 | [Reductions](unit-1-encodings-certificates-reductions.md#week-3-reductions-and-binary-subset-sum) | reductions and binary SUBSET-SUM | [the language](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-01/subset-sum-dec.md), [NP-completeness](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-06/subset-sum-dec-np-complete.md) |
| 4 | [Tables](unit-2-tables-and-approximation.md#week-4-pseudopolynomial-tables) | pseudopolynomial tables | [knapsack table correctness](../../../blueprint/roadmap/ComputerScience/dynamic-programming/zero-one-knapsack-problem/solve-correct.md), [its exact count](../../../blueprint/roadmap/ComputerScience/dynamic-programming/zero-one-knapsack-problem/solve-time.md) |
| 5 | [Guarantees](unit-2-tables-and-approximation.md#week-5-minimization-maximization-and-charging) | minimization, maximization, charging | [approximation ratios](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/approximation-algorithms-and-approximation-ratios.md), [edge-scan vertex cover](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/vertex-cover-2-approximation/approx-vertex-cover-two-approximation.md) |
| 6 | [Set packing](unit-2-tables-and-approximation.md#week-6-greedy-set-packing) | greedy set packing | [the square-root greedy rule](../../../blueprint/roadmap/GameTheory/mechanism-design/combinatorial-auctions/the-los-greedy-mechanism-is-truthful-and-m-approximate.md) (allocation half only) |
| 7 | [Fractional knapsack](unit-3-knapsack.md#week-7-fractional-knapsack) | density order and a dual certificate | — |
| 8 | [Density prefix](unit-3-knapsack.md#week-8-the-integral-density-prefix) | the better of a prefix and a singleton | — |
| 9 | [Profit table](unit-3-knapsack.md#week-9-a-profit-indexed-exact-table) | exact table indexed by profit | [FPTAS for knapsack](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/fptas-for-the-knapsack-problem.md) (its expansion) |
| 10 | [Scaling](unit-3-knapsack.md#week-10-a-fully-polynomial-approximation-scheme) | a fully polynomial approximation scheme | [rounding loss](../../../blueprint/roadmap/ComputerScience/dynamic-programming/zero-one-knapsack-problem/profit-scaling-for-0-1-knapsack/opt-val-le-add-of-scaled-opt.md), [FPTAS for knapsack](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/fptas-for-the-knapsack-problem.md) |
| 11 | [Expectation](unit-4-randomization.md#week-11-random-assignments-and-expectation) | random assignments and expectation | [the random-cut sum](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/goemans-williamson-max-cut-algorithm/max-cut-the-random-cut-and-local-search/sum-cut-count.md) |
| 12 | [Tails](unit-4-randomization.md#week-12-tails-and-the-probabilistic-method) | tails and the probabilistic method | [Hoeffding for averages](../../../blueprint/roadmap/Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md) |
| 13 | [Derandomization](unit-4-randomization.md#week-13-derandomization-by-conditional-expectations) | conditional expectations | [the method](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/semidefinite-rounding-for-two-variable-csps/method-of-conditional-expectations.md), [deterministic weighted cut](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/semidefinite-rounding-for-two-variable-csps/derandomized-max-cut-half.md) |
| 14 | [Rounding](unit-4-randomization.md#week-14-randomized-rounding-for-max-sat) | randomized rounding for MAX SAT | [Lemma 3.1](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/rounding-factor-mul-le-clause-sat-prob.md), [Theorem 4.1](../../../blueprint/roadmap/ComputerScience/approximation-algorithms/randomized-rounding-for-max-sat/three-quarters-le-max-expected-weight.md) |
| 15 | [Capstone](unit-5-capstone-and-frontier.md) | two cases end to end; the dated frontier | [the P versus NP question](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/the-p-versus-np-problem.md), [an NP-complete problem in P](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/consequences-of-canonical-polynomial-time-reduct/p-eq-np.md) |

Prerequisites by week: week 1 none; week 2 needs week 1; week 3 weeks 1–2; week 4 weeks 1–3;
week 5 weeks 1–2; week 6 week 5; week 7 weeks 4–5; week 8 week 7; week 9 weeks 4 and 7; week 10
weeks 8–9; week 11 week 5 and elementary probability; week 12 week 11; week 13 weeks 11–12;
week 14 weeks 7 and 11; week 15 weeks 1–14.

## How each week runs

Weeks 1 to 14 each have a prerequisite, an objective, one worked proof and three graduated
exercises: **compute** a small case by hand, **explain or refute** a tempting claim with a
counterexample, and **prove** a short statement. Week 15 instead has two capstone cases and one
checked exercise. Solutions follow each exercise. The independent Python worksheet recomputes
the worked numerical cases it covers. The Lean capstone checks the full records from the wire
inputs, including the 65-bit knapsack input and the 520 instructions counted after decoding.
Run the [worksheet](check_exercises.py) with the Python standard library; it does not require Lean:

```bash
python3 docs/teaching/algorithms-for-econcs/check_exercises.py
```

## What carries proof credit

[`status.md`](status.md) distinguishes library results present at the historical audit pin from
results supplied by the listed PR revisions. For each exercise it points to the relevant
library theorem, test, or worked proof and identifies claims that have no separate Lean proof.

Reuse the library statements in [the proof index](status.md) rather than reproving them.
[Start with the foundations lesson](../examples/EconCSFoundations.lean) for descriptions, partial
decoders and the probabilistic method. [Cross-topic exercises](../examples/EconCSExercises.lean)
then combine results across units.
[The capstone client](../examples/EconCSCapstones.lean) starts with two wire words and shows the
returned witnesses, objective values and costs. [Unit 5](unit-5-capstone-and-frontier.md#the-minimal-client)
gives the commands and expected output. The required CI build compiles all three Lean lessons with
warnings treated as errors. Run the Python worksheet separately to check the numerical examples.

## Assessment

30% weekly proofs; 25% computed cases checked against an independent brute force; 15%
counterexamples that break a tempting claim; 30% capstone. A submitted guarantee earns credit
only with its quantifiers, its benchmark and, for a cost claim, its cost model and input
encoding.

## Sources

- **[WS]** D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
  Cambridge University Press, 2011, electronic edition <https://www.designofapproxalgs.com/>:
  §1.1; §3.1, pp. 65–68 (Algorithm 3.1 and Theorem 3.1, p. 66; Definition 3.2, p. 67;
  Algorithm 3.2 and Theorem 3.5, p. 68) and Exercise 3.1, p. 77; §5.1, pp. 106–108 (Theorem
  5.1, p. 106; Theorem 5.3, pp. 107–108); §5.2, pp. 108–110; §§5.4–5.5, pp. 111–116; Exercise
  5.2, pp. 135–136.
- **[R]** T. Roughgarden, *CS364A: Algorithmic Game Theory*, Lecture 4, Stanford, Fall 2013,
  <https://timroughgarden.org/f13/l/l4.pdf>, §2.2, Theorem 2.1 and its proof sketch, pp. 4–5.
  Only the allocation rule and its guarantee are used.
- **[AGN]** L. Blumrosen and N. Nisan, "Combinatorial Auctions", Chapter 11 of N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press, 2007: Figure 11.1, p. 274, and Lemma 11.10 with its proof, p. 275. Only the
  allocation bound is used, not the mechanism of Theorem 11.8.
- **[S]** M. Sipser, *Introduction to the Theory of Computation*, 3rd ed., Cengage, 2013,
  §§7.1–7.5 (time, P, verifiers and NP, reductions, SUBSET-SUM).
- **[DPV]** S. Dasgupta, C. Papadimitriou and U. Vazirani, *Algorithms*, McGraw-Hill, 2008,
  §6.4 (0/1 knapsack, without repetition).
- **[GW]** M. X. Goemans and D. P. Williamson, "New 3/4-approximation algorithms for the maximum
  satisfiability problem", *SIAM J. Discrete Math.* 7(4) (1994), 656–666, Lemma 3.1 and
  Theorem 4.1.
- **[H]** W. Hoeffding, "Probability inequalities for sums of bounded random variables",
  *J. Amer. Statist. Assoc.* 58 (1963), 13–30, Theorem 2.
- **[C]** S. Cook, "The P versus NP problem", official problem description, Clay Mathematics
  Institute, <https://www.claymath.org/millennium/p-vs-np/>.

Small exercises and counterexamples not attributed above are original to this course.
