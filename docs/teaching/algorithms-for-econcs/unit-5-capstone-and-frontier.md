# Unit 5: capstone and the dated frontier (week 15)

[Course page](README.md) · [status of every name used here](status.md)

**Prerequisite:** weeks 1–14. **Reading:** [C]; [S] §7.4.
**Objective:** run two cases end to end from imported Lean modules, classify every guarantee
used, and state the open question with its quantifiers.

## The minimal client

Run these [worked proofs](../examples/EconCSExercises.lean) and the
[executable capstones](../examples/EconCSCapstones.lean) from a built repository checkout
containing the sources listed in [the proof index](status.md):

```bash
lake env lean -DwarningAsError=true docs/teaching/examples/EconCSFoundations.lean
lake env lean -DwarningAsError=true docs/teaching/examples/EconCSExercises.lean
lake env lean -DwarningAsError=true docs/teaching/examples/EconCSCapstones.lean
python3 docs/teaching/algorithms-for-econcs/check_exercises.py
```

The capstone file reads the 65-bit knapsack word, runs five methods, and prints two original-index
witnesses: `[1, 2]` for the exact method and `[0]` for the scheme at `ε = 1/2`. It reads the
8-bit graph word and prints the three vertex bits, the score trace, and the independently
computed optimum. The equalities `caseA` and `caseB` check those complete records in the kernel.
As a negative control in a scratch copy, change the expected fractional value from `13/2` to `7`;
the first proof must fail. `#eval` displays an answer; the theorem checks it.

## Case A: one knapsack instance, five answers

Items `(3, 5), (2, 3), (2, 3)` as (weight, value), numbered 0, 1, 2, capacity 4. Encoded as the
canonical pair (capacity, item list) of week 4, the input has `7 + 17 + 15 + 15 = 54` bits; the
scheme's input, with the accuracy `ε = 1/2` framed in front, has 65 bits.

| Algorithm | Answer | Kind of guarantee | Where |
|---|---|---|---|
| Capacity table | value 6, `3·5 + 3 = 18` events | exact solution; resource bound under the declared cost model | week 4, `solve_correct`, `solve_time` |
| Fractional fill | `13/2` | exact for the fractional relaxation; an upper bound on the integral optimum | week 7 |
| Better of the prefix and the best singleton | prefix 5, singleton 5, rule returns 5 | approximation of the **rule**: `2 · 5 ≥ 6`; the prefix alone has no constant factor (week 8, exercise 2) | week 8 |
| Profit table | value 6 with a witness set | exact solution; resource bound: at most `14(n + 1)(P + 1) + 28n + 6 = 762` word-RAM instructions | week 9 |
| Scheme, `ε = 1/2` | scaled values `6, 3, 3`; returns item 0, value 5 | approximation: `5 ≥ (1 − ε) · 6`; resource bound: at most `106 n³/ε + 1 = 5725` word-RAM instructions | week 10 |

The scheme ties: item 0 alone and items 1 and 2 together both have scaled value 6, and the table
returns the lighter selection. The approximation guarantee holds for either rounded optimum. The
client reports 18 capacity-table events and 520 FPTAS instructions; these counts use different
models. The decoder and the client's display of original positions are not part of either timing
theorem. `approx_operands_lt`
bounds the input and rounding products; `approx_run_width_lt` covers the intermediate maxima and
the solver on the loaded and rounded arrays. These are local array indices, not flat addresses.

## Case B: the unit triangle, four answers

The complete graph on vertices 0, 1, 2 with unit weights. For this capstone only, the input word
is the framed number of vertices followed by one adjacency bit per pair `(i, j)` with `i < j`, in
lexicographic order (01, 02, 12); the unit weights are implicit, and no general encoding of
weighted graphs is defined. The word is `11110 111`, 8 bits (the reading client checks the record from that very word).

| Method | Answer | Kind of guarantee | Where |
|---|---|---|---|
| Uniform random cut | mean `3/2`; empty with probability `1/4` | expected objective; not a worst case | week 11, `sum_cutCount` (12 cut edges over 8 assignments) |
| Best of `k ≥ 1` independent cuts | empty with probability `(1/4)^k`; for `t ≥ 0`, all `k` runs are at most `3/2 − t` with probability at most `exp(−2k t²/9)` | tail probability | week 12 |
| Conditional expectations | the cut `010`, weight 2 | deterministic approximation, here optimal | week 13 |
| Exhaustive search | `OPT = 2` | exact, exponential in the number of vertices | weeks 11, 13 |

## Capstone task

For each case, hand in: the encoded input and its bit length; each algorithm's output; which of
the five kinds of guarantee ([course page](README.md#five-kinds-of-guarantee)) each theorem
gives, with its quantifiers and benchmark; and the cost model behind every count. Then make a
guarantee tight **on the same problem**: for case A, the week-8 family `(n + 1, n + 1), (n, n),
(n, n)` at capacity `2n`, where the rule returns `n + 1` against the optimum `2n`, and the family
`(1, 2), (W, W)` with `W ≥ 5`, where the prefix alone falls below half; for case B, a single edge
of weight `w`, where the random cut's mean `w/2` is exactly half the optimum. Explain which of
the other guarantees change and why. Grading follows the course
[assessment](README.md#assessment).

## The frontier, as of 4 December 2026

**The question.** Is every language with polynomial-time verifiable certificates decidable in
polynomial time? With the canonical classes of week 2:

```
P  = { L | IsPolyTime L }
NP = { L | ∃ polynomial p, ∃ R with IsPolyTime R,
           ∀ x, L x ↔ ∃ w, |w| ≤ p(|x|) ∧ R (x, w) }
Question: NP ⊆ P ?
```

The inclusion `P ⊆ NP` is proved (`Cslib.Complexity.P_subset_NP`, with the empty certificate).
The question is one of the Millennium Prize Problems of the Clay Mathematics Institute, and the
Institute's page lists it as unsolved on the date above [C].

**What is known in this course.** Binary SUBSET-SUM is NP-complete for the canonical classes
(`subsetSumDec_npComplete`, week 3). The dense knapsack table has a declared count polynomial in
the input length when the capacity is bounded by a polynomial in the number of items (week 4,
exercise 3); that is a count under its declared `TimeM` cost model. Knapsack has a fully
polynomial approximation scheme (week 10), whose instruction count is bounded in a word RAM
starting from the decoded input. Neither is a bound for the canonical Turing machines of week 2.
The lower bounds in week 4 apply to named algorithms under their declared cost models, not to
every algorithm for the problem.

**What does not follow.** NP-completeness does not show `SUBSET-SUM ∉ P`; a pseudopolynomial
table does not show `SUBSET-SUM ∈ P`; an approximation scheme does not decide SUBSET-SUM exactly;
a declared `TimeM` cost does not place a language in `P` (week 2).

### Checked exercise: what SUBSET-SUM in P would give

**Claim.** If `subsetSumDec ∈ P` then `NP ⊆ P`, and therefore `P = NP`.

*Proof.* `subsetSumDec_npComplete` gives a polynomial-time many-one reduction `f` from any
`L ∈ NP`, with `L x = subsetSumDec (f x)`. If `subsetSumDec` is decided in polynomial time, so is
its composition with `f` (`MetaMathlibExt.ComplexityTheory.comp_mem_P`), which is `L`. With
`P ⊆ NP` this gives `P = NP`. ∎

Apply `Cslib.Complexity.NPHard.NP_subset_P` to the hardness half of `subsetSumDec_npComplete`
for the first conclusion. For equality, apply `Cslib.Complexity.NPComplete.P_eq_NP` to
`subsetSumDec_npComplete` and the assumed membership in `P`
([blueprint page](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/consequences-of-canonical-polynomial-time-reduct/p-eq-np.md)).

This is an **implication**. Its hypothesis is exactly what nobody knows how to prove; the kernel
check certifies the implication, not `P = NP`, and not its negation.
