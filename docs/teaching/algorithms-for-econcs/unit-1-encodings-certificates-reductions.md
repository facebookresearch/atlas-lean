# Unit 1: encodings, certificates and reductions (weeks 1–3)

[Course page](README.md) · [status of every name used here](status.md)

Complexity statements are about words. Before anything is called polynomial, the input has to be
written down as a finite list of bits and its length counted. This unit fixes the canonical
encodings, separates checking a certificate from finding one, and reads the NP-completeness of
binary SUBSET-SUM as a statement about one concrete language.

Notation: bits are `0` and `1` (false and true); `|x|` is the length of a word `x`; numbers are
written in binary **least significant bit first**, with no trailing `0`, so `6` is `011` and `0`
is the empty word. Positions in lists, masks and words are numbered from `0`, as in the Lean
files.

## Week 1: words, inputs and succinct descriptions

**Prerequisite:** none. **Reading:** [S] §7.1.
**Objective:** measure input length in bits, and tell an explicit word from a short description
of it.

### Notes

A word is explicit: its length is the number of bits it has. The **self-delimiting form** of a
word `b₁ … bₙ` writes each bit as `1 bᵢ` and ends with `0`, so it has length `2n + 1`; the empty
word becomes `0`. Concatenating self-delimited blocks gives a word that can be parsed back
uniquely. This is the repository's
[`MetaMathlibExt.BitstringEncoding.delimit`](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/delimit.md),
and every canonical encoding of a pair or a list below is built from it. For a list of numbers
with at most `m` binary digits each, the framed length is at most `(list length)·(2m + 1)`
([`Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/cook-levin/conversions-between-bit-string-encodings/size-bounds-for-the-canonical-framed-codecs/list-nat-encode-length-le.md)).

A **succinct description** names a word without writing it. Take the description of the run of
`n` copies of a bit `b`: the bit `b` followed by the self-delimited binary numeral of `n`. It is
not the run itself; expanding it is a computation whose output can be exponentially longer than
its input. A succinct problem (inputs are descriptions) and its explicit version (inputs are the
expanded words) are different languages, even when they ask the same question.

### Worked proof: a linear description with exponential output

**Claim.** For every `k ≥ 0` the binary numeral of `2ᵏ` has `k + 1` bits, its self-delimited
form has `2k + 3` bits, and the description of the run of `2ᵏ` ones has `2k + 4` bits, while the
run has `2ᵏ` bits.

*Proof.* The binary expansion of `2ᵏ` is `k` zeros followed by a one, `k + 1` digits, and the
least-significant-first word is `0ᵏ1`. In Lean, the length of the numeral of `n` is `n.size`
(`MetaMathlibExt.BinaryNatEncoding.length_encodeNat`) and `(2ᵏ).size = k + 1` (Mathlib's
`Nat.size_pow`). Self-delimiting doubles the length and adds one, giving `2(k + 1) + 1 = 2k + 3`;
the leading bit `b` adds one more. The run is `List.replicate (2ᵏ) b`, of length `2ᵏ`
(`List.length_replicate`). ∎

So no fixed polynomial in the description length `2k + 4` bounds the output length `2ᵏ`.
In a model that emits at most one output bit per step, writing the expansion therefore takes
at least `2ᵏ` steps on a description of length `2k + 4`. The same numeral read in unary instead
(`n` ones, Mathlib's `unaryEncodeNat`, with
`Computability.unary_decode_encode_nat` recovering `n`) has length `n` itself: unary inputs are
as long as the runs they describe.

### Exercises

1. **Compute.** Decode the description `1 1 0 1 0 1 0 1 1 0` (bit `1`, then a self-delimited
   numeral) and write its expansion. What does the description of the empty word look like?

   *Solution.* After the leading `1`, the pairs `10 10 10 11` give the payload `0001` and the
   final `0` ends the block. Least significant bit first, `0001` is `8`, so the expansion is
   eight ones. The empty word is the run of length `0` of **either** bit, so it has two
   descriptions, `0 0` and `1 0` (the bit, then the self-delimited empty numeral `0`):
   descriptions are not unique. Each has length 2 while the word has length 0.

2. **Refute.** "Expanding a description preserves length." "Every word has a shorter
   description."

   *Solution.* Compare whole descriptions with their runs. The run of one `1` has the
   description `1 110` of length 4 but has length 1, so expansion can shrink a word. The run of
   sixteen ones has the description `1` followed by the framed numeral `00001`, length
   `1 + 11 = 12`, but has length 16, so expansion can also lengthen it. (Small runs do not show
   this: the run of three ones has a 6-bit description.)

   For the second claim, count. There are `2^L` words of length `L` but only
   `1 + 2 + … + 2^(L−1) = 2^L − 1` words shorter than `L`. A decoder, even a partial one, turns
   each shorter word into at most one word of length `L`, so some word of length `L` has no
   shorter description; for `L = 0` the empty word has none (`incompressible`). The count
   is also quantitative: when `c ≤ L`, a description at least `c` bits shorter has length at most `L − c`, so
   fewer than `2^(L−c+1)` of the `2^L` words have one (`few_compress`). For `c = 1` that
   allows all but one word, so the count does not say that most words are incompressible by one
   bit. For `L ≥ 10`, fewer than `2^(L−9)` words can be shortened by ten bits, a fraction below `1/512`; for `L < 10` no such word exists.

3. **Prove.** In a model that emits at most one bit per step, an algorithm that writes the entire
   expanded run cannot satisfy “steps ≤ p(description length)” for any fixed polynomial `p`.

   *Solution.* Writing an output of length `2ᵏ` takes at least `2ᵏ` steps. Replace `p` by the
   polynomial whose coefficients are the absolute values of those of `p`; it is at least `p` on
   nonnegative arguments. If it has degree `d` and largest coefficient `c`, then for `L ≥ 1`
   it is at most `c(d + 1)Lᵈ`, and at `L = 2k + 4` this is smaller than `2ᵏ` for all large `k`,
   because `2ᵏ/kᵈ → ∞`. The obstacle is the output length; it says nothing about problems whose
   answer is one bit.

## Week 2: resources and certificates

**Prerequisite:** week 1. **Reading:** [S] §§7.1–7.3.
**Objective:** use the canonical classes; separate a declared cost from a machine bound and a
verifier from a solver.

### Notes

A **decision problem** is a function from words to `{true, false}`. The canonical
[polynomial-time](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
predicate `MetaMathlibExt.ComplexityTheory.IsPolyTime` asks for a finite multi-stack Turing
machine that halts within `p(|x|)` steps on the canonical encoding of every input `x`.
[`P`](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
collects the decision problems with such a decider.
[`NP`](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
collects those `L` with a polynomial `p` and a polynomial-time verifier `R` such that `L x` holds
exactly when some certificate `w` with `|w| ≤ p(|x|)` makes `R (x, w)` true.

The tables and scans of weeks 4, 5, 9 and 10 are written in CSLib's `TimeM`, which pairs a value
`ret` with a *declared* cost `time`; the greedy set packing of week 6 and the density rules of
weeks 7 and 8 are plain functions with no cost annotation. The cost is an annotation chosen by the author, not a measured machine
count. [`Cslib.TimeMComplexity.exists_decidesInDeclaredPolyTime`](../../../blueprint/roadmap/TheoryOfComputation/complexity-classes/polynomial-time-in-a-cost-annotated-programming/exists-decides-in-declared-poly-time.md)
makes the point sharply: every decision problem, however hard, has a `TimeM` decider of declared
cost zero, namely `fun x => pure (L x)`; taking `L = subsetSumDec` specializes the same construction to SUBSET-SUM.
The declared cost is `0` by `TimeM.time_pure`, not because a machine can decide the language
without work. A freely chosen cost annotation does not define a machine complexity class
([complexity framework notes](../../complexity-framework.md)).

For SUBSET-SUM the certificate is a **mask**: bit `i` says whether number `i` is chosen; missing
bits count as `0`. The verifier `Cslib.Complexity.Karp.SSVerify.ssCheck x w` decodes `x` and
compares the chosen sum with the target. On a canonical instance word it accepts exactly when the
chosen sum is the target
([`SSVerify.ssCheck_encode`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-06/ss-check-encode.md)),
every sublist of the numbers is chosen by some mask whose length is the number of numbers, `|as|`
(not the length of the sublist)
([`SSVerify.exists_pick`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-04/exists-pick.md)),
and the language is characterized by masks no longer than the input
([`SSVerify.subsetSumDec_iff`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-04/subset-sum-dec-iff.md)).

### Worked proof: a certificate exists exactly when the exact table hits the target

Let `E(as, t)` be the value returned by the exact sparse-list subset-sum algorithm
`Cslib.Algorithms.Lean.ExactSubsetSum.exactSubsetSum` of week 4. Its optimality theorem
`exactSubsetSum_optimal` says: `E(as, t)` is the sum of some sublist of `as`, `E(as, t) ≤ t`, and
every sublist sum that is at most `t` is at most `E(as, t)`.

**Claim.** For all `as` and `t`: some mask `w` has `ssCheck (encodeSS as t) w = true` if and
only if `E(as, t) = t`.

*Proof.* (⇒) By `ssCheck_encode`, the chosen numbers `pick as w` sum to `t`, and `pick as w` is a
sublist of `as`. Its sum `t` is at most `t`, so optimality gives `t ≤ E(as, t)`; with
`E(as, t) ≤ t` we get equality. (⇐) If `E(as, t) = t`, optimality supplies a sublist `l` of `as`
with sum `t`; `exists_pick` turns `l` into a mask `w` with `pick as w = l`; and `ssCheck_encode`
turns `(pick as w).sum = t` into acceptance. ∎

The proof uses the verifier only through its specification, and the solver only through its
optimality theorem. It says nothing about the running time of either.

### Exercises

1. **Compute.** Write `encodeSS [3, 3] 6` and run the verifier on masks `11`, `10` and `1`.

   *Solution.* Blocks: `6 = 011` gives `1011110`; `3 = 11` gives `11110` twice, so the word is
   `1011110 11110 11110`, 17 bits. Mask `11` chooses both positions, sum 6: accept. Masks `10`
   and `1` choose one position (a missing bit is `0`), sum 3: reject. The two copies of `3` are
   different positions of the list.

2. **Refute.** "With one `3` and target 6, a certificate may use the `3` twice." "A verifier
   that accepts has found the answer."

   *Solution.* Every mask selects a sublist of `[3]`, which is `[]` or `[3]`, with sum 0 or 3,
   so every mask is rejected (the matching `SubsetSumVerifyTests` proof quantifies over every `w`). For the second
   claim: the verifier is handed `w`; it decides whether that `w` works. Nothing in its
   definition searches for `w`. A solver must decide existence without being given `w`.

3. **Prove.** If `ssCheck x w = true` then `x` is a yes-instance.

   *Solution.* The claim is for an arbitrary word `x`. The verifier rejects every word that
   does not decode, so acceptance forces `decodeSS x = some (as, t)`, and then
   `decodeSS_eq_some` gives `x = encodeSS as t`. `subsetSumDec_iff` says `x` is a yes-instance
   iff some `w'` with `|w'| ≤ |x|` is accepted. Truncate the accepted `w` to `w' = take |x| w`:
   the number of numbers is at most `|x|` (each block has at least one bit), so
   `pick as w' = pick as w` and `w'` is accepted.

## Week 3: reductions and binary SUBSET-SUM

**Prerequisite:** weeks 1–2. **Reading:** [S] §§7.4–7.5.
**Objective:** read a completeness theorem as quantifiers over one fixed language, and run that
language on well-formed and malformed words.

### Notes

The course uses exactly one SUBSET-SUM language:
[`Cslib.Complexity.Karp.subsetSumDec`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-01/subset-sum-dec.md).
It accepts a word `x` exactly when `x = encodeSS as t` for some list `as` and target `t` and
some sublist of `as` sums to `t`. The encoding
[`encodeSS`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-01/encode-ss.md)
writes the target first and then each number, each as a self-delimited canonical binary
numeral. Every other word is rejected: a truncated block, a dangling bit, and a block whose
payload ends in `0` (a non-canonical numeral). Being decodable is a property of the word, not
of a round trip from some instance.

A polynomial-time many-one reduction from `A` to `B` is a canonical polynomial-time map `f` on
words with `A x = B (f x)` for every `x`. The repository proves
[`subsetSumDec_mem_NP`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-06/subset-sum-dec-mem-np.md),
the reduction `vertexCoverDec_polyManyOneRed_subsetSumDec` from VERTEX-COVER, and
[`subsetSumDec_npComplete`](../../../blueprint/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/subset-sum/part-06/subset-sum-dec-np-complete.md):
`subsetSumDec ∈ NP` and every `L ∈ NP` reduces to it. The reduction goes **from** a known hard
problem **to** SUBSET-SUM; that direction makes SUBSET-SUM hard. Its numbers are base-4 digit
strings with one digit per vertex pair, so they are exponentially large in value but have
polynomially many bits. Written in unary the same instances would be exponentially long. It is a
standard fact of complexity theory that SUBSET-SUM with unary numbers is in P; it is not proved
in this repository and the course states it without proof. The repository's tables of week 4 do not prove that
fact: their counts are selected events under a declared `TimeM` cost model, not bounds for the
canonical Turing machines of week 2, and the course does not use them as evidence for it.

### Worked proof: what the completeness theorem does and does not say

**Claim.** `subsetSumDec_npComplete` does not imply `subsetSumDec ∉ P`.

*Proof.* The theorem has the form `S ∈ NP ∧ ∀ L ∈ NP, L ≤ S`. If `P = NP`, both conjuncts would
still hold and `S` would be in `P`. So the theorem is consistent with `S ∈ P` unless `P ≠ NP`
is proved. What it does give is a conditional: `S ∈ P → NP ⊆ P` (week 15). ∎

### Exercises

1. **Compute.** Classify these words: `encodeSS [3, 3] 6`, `encodeSS [3] 6`, `0`,
   `encodeSS [] 1`, the empty word, `1`, `1111100`, and `encodeSS [3] 3` followed by `1`.

   *Solution.* Yes; no; `0` is `encodeSS [] 0` (target 0, no numbers) and the empty sublist sums
   to 0, so yes; `encodeSS [] 1` is no; the empty word is no (every instance word has at least
   the target block); `1` is a truncated block, no; `1111100` has payload `110`, which decodes to
   3 but is not the canonical numeral `11` of 3, so it is no; the last word has a dangling bit
   after a complete instance and is no. `classify_subset_sum_words` proves all eight results for the recognizer. The worksheet checks them independently.

2. **Refute.** "NP-completeness of SUBSET-SUM proves that no polynomial-time algorithm exists."
   "The week-4 table puts SUBSET-SUM in P."

   *Solution.* The first is the worked proof. For the second, the table's count is polynomial in
   the *value* of the target, not necessarily in the encoded length `L`. The one-item knapsack
   family takes `2ᵏ + 2` events on `2k + 12` bits. The powers-of-two SUBSET-SUM family takes at
   least `2ⁿ − 1` events on `L = n² + 4n + 1` bits: this is exponential in `n` and
   superpolynomial in `L`, not an exponential-in-`L` lower bound. Neither count bounds a
   canonical Turing machine, nor rules out a different polynomial-time algorithm.

3. **Prove.** For every instance word, a mask of length at most `|x|` suffices.

   *Solution.* Each number contributes a block of at least one bit, so the list length is at
   most the length of the concatenated blocks (`SSVerify.length_le_flatMap`), which is at most
   `|encodeSS as t|`. A mask of length `|as|` therefore has length at most `|x|`, and
   `exists_pick` provides one for every sublist.
