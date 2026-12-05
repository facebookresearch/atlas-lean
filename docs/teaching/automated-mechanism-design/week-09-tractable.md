# Week 9 — A tractable case: generalized social welfare with payments

[Course overview](../automated-mechanism-design.md) · Previous: [Week 8](week-08-certificates.md) · Next: [Week 10](week-10-vcg-benchmark.md)

**Prerequisites.** Weeks 1–2 and the bit model of arithmetic on binary rationals.

**Lean prerequisites.** The [dominant-strategy predicate](../../../MathlibExt/GameTheory/MechanismDesign/RevelationPrinciple.lean#L80) with one agent. The [Groves payment](../../../MathlibExt/GameTheory/MechanismDesign/VCG.lean#L97) is the multi-agent relative of this week's payment.

**Objectives.**

1. State [CS, §6, Theorem 3] with every hypothesis.
2. Prove that the constructed mechanism is DSIC, maximizes `g` ex post, and is optimal in expectation among **all** rules.
3. Give a real polynomial bound in the bit model, not only a count of unit-cost operations. State the promise and what happens off it.

## Lesson

**Setting** [CS, Definitions 1–2, 5]. There is one reporting agent. The type set `T` and outcome set `O` are finite, nonempty and listed explicitly. The prior `γ` on `T` is normalized, and the threshold is `G`. The agent's utility is `u(θ, o) + π(θ)`, quasilinear, where `π` is the payment **to** the agent (charge `t = −π`). The payment is unrestricted in sign. Outcomes are deterministic. The objective is a *generalized social welfare function* `g(θ, o) = u(θ, o) + v(o)`, where `v` describes silent parties. **No participation constraint is imposed.** Theorem 3 is not a revenue theorem and not an IR theorem.

**Algorithm.**

1. For each `θ`, scan `o` in a fixed order and keep the first `o` with the largest `g(θ, o)`. Call it `o*(θ)`.
2. Pay the agent `π(θ) = v(o*(θ))`, that is, charge `−v(o*(θ))`.

**Theorem.**

- (DSIC) For all `θ, θ'`: `u(θ, o*(θ')) + π(θ') ≤ u(θ, o*(θ)) + π(θ)`.
- (Ex-post maximization) `g(θ, o*(θ)) = max_o g(θ, o)`.
- (Optimality) For nonnegative weights `γ`, every rule, manipulable or not and deterministic or randomized, has weighted sum `∑_θ γ(θ) g(θ, ·)` at most `∑_θ γ(θ) max_o g(θ, o)`, and the mechanism attains this. When `γ` is a probability distribution, this weighted sum is the expected objective.
- (Decision) For nonnegative weights `γ`, the instance is a yes-instance iff `∑_θ γ(θ) g(θ, o*(θ)) ≥ G`. With normalized weights the left side is the expected objective. With a negative weight the equivalence can fail (Exercise 9.5).

*Proof.* The agent's utility from reporting `θ'` is `u(θ, o*(θ')) + v(o*(θ')) = g(θ, o*(θ'))`, which is at most `g(θ, o*(θ))` because `o*(θ)` maximizes `g(θ, ·)`. For optimality, first take a deterministic rule: at each type its value `g(θ, o(θ))` is at most `g(θ, o*(θ))`, and multiplying by `γ(θ) ≥ 0` and summing preserves the inequality. A randomized rule draws its outcome at each type from a probability vector, so its value at that type is an average of the values `g(θ, ·)`, again at most the maximum; then sum as before. [CS, Theorem 3] concerns deterministic mechanisms with payments; the comparison with randomized rules is this elementary averaging step. The decision claim follows from optimality.

**Counted operations** (unit cost). Forming `g` takes `|T||O|` additions. The scans take `|T|(|O| − 1)` comparisons. Choosing payments takes `|T|` lookups. The expectation takes `|T|` multiplications and `|T| − 1` additions, and the threshold test takes 1 comparison. That is `O(|T||O|)` operations. The counted implementation accumulates the sum starting from `0`, so it spends `|T|` additions on the expectation rather than `|T| − 1`. Its exact count is `|T|(|O| − 1) + 1` comparisons and `|T||O| + 2|T|` ring operations. [CS] states "O(|Θ||O|) time".

**Bit cost.** Unit-cost counting is not a binary polynomial-time proof by itself. Let `L` be the total bit length of the input rationals, and write `ℓ(a/b)` for the larger of the bit lengths of `|a|` and `b`. Positive denominators are assumed.

- `a/b + c/d = (ad + bc)/(bd)` and `a/b ≤ c/d ⟺ ad ≤ bc`. Each is polynomial in the operand lengths, and with `ℓ` as just defined a result's length is at most the sum of the operand lengths plus one. (Summing numerator and denominator lengths instead would fail: `1/8 + 1/8` computed as `16/64` has 12 bits against 5 + 5 + 1. The Lean representation keeps the numerator as a difference of two naturals and the denominator, all unreduced, takes `lenQ` as the maximum of the three lengths, and proves `lenQ(x + y), lenQ(x · y) ≤ 2 lenQ(x) + lenQ(y) + 1`, with `x` the first operand; either bound gives `O(L²)` below.)
- Each `g(θ, o)` therefore has length at most `ℓ(u(θ, o)) + ℓ(v(o)) + 1 ≤ L + 1`.
- The weighted sum `∑_θ γ(θ) g(θ, o*(θ))` has a denominator that divides the product of its terms' denominators. Its length is at most the sum of the terms' lengths plus `log₂|T|`. One `v` entry may be reused for many types, so this is at most `|T|(L + 1) + 2L + log₂|T| = O(L²)`.
- The final comparison with `G` multiplies numbers of `O(L²)` bits.

So `O(|T||O|)` operations on `O(L²)`-bit numbers cost time polynomial in `L` **in a bit-cost model** that charges each bit operation, read and copy. Two such models are worth separating. In the first, table entries are read by random access and only arithmetic on their bits is charged. In the second, the input rows are read sequentially, every input bit walked over or copied is charged, no table of intermediate results is formed, and every bit of the emitted mechanism is charged as it is written. Some bookkeeping is still free: loop control (a loop index and the program step it selects), the outcome index carried by the recursion of the row scan, and keeping a pointer to the head of each input list. So not every address computation is costed. In that serial model the procedure's cost is bounded by a fixed polynomial in the number of input bits. Neither model is a Turing-machine simulation, and no Turing-machine theorem is claimed here.

**From raw bits.** An input can also be given as one bit string: a header giving the numbers of types and outcomes, then the tables `u` and `g`, the prior and the threshold, each rational in a self-delimiting signed binary field. A decoder accepts a string exactly when it is the code of an instance of the declared shape with positive denominators, and returns that instance. Three statements should be kept apart.

1. *Arithmetic decision, every string.* On every bit string `w`, the procedure answers `true` exactly when `w` decodes to an instance whose arithmetic decision (check the promise, then compare the constructed value with the threshold) is `true`. Strings that are not codes get `false`. Its cost is bounded by a fixed polynomial in the length of `w`.
2. *Economic decision.* The arithmetic decision is `true` exactly when `g` is generalized social welfare for `u` **and** some nonmanipulable mechanism reaches the threshold, provided the prior weights are nonnegative.
3. *Expectation.* Reading the compared quantity as an expected objective also needs the weights to sum to one.

The decoder is syntactic: it checks shape and positive denominators, but it does **not** check that the prior weights are nonnegative or that they sum to one. Statements 2 and 3 are therefore conditional on those properties of the decoded instance.

**The promise.** If an instance supplies `g` instead of `v`, fix a reference type `θ₀` and set `v(o) = g(θ₀, o) − u(θ₀, o)`. Then **verify** `g(θ, o) − u(θ, o) = v(o)` for all `θ, o`, which takes `|T||O|` subtractions and comparisons. If the check fails, `g` is not generalized social welfare, and the theorem does not apply. For general objectives, deterministic design with payments is NP-complete [CS, Theorem 4].

## Exercises

**9.1 (warm-up).** `T = {θ₁, θ₂}`, equally likely; `O = (a, b)`; `u(θ₁, ·) = (0, 1)`, `u(θ₂, ·) = (0, 3)` and `v = (2, 0)`. Run the algorithm.

*Answer.* `g(θ₁, ·) = (2, 1)`, so `o*(θ₁) = a` and `π(θ₁) = v(a) = 2`. `g(θ₂, ·) = (2, 3)`, so `o*(θ₂) = b` and `π(θ₂) = 0`. The expected `g` is `1/2·2 + 1/2·3 = 5/2`, so the instance is a yes-instance at threshold `5/2` and a no-instance at `3`.

**9.2 (falsification: drop the silent-agent transfer).** Use the same instance with `π = 0`. Is it DSIC?

*Answer.* No. `θ₁` truthfully gets `u(θ₁, a) = 0`, and by reporting `θ₂` it gets `u(θ₁, b) = 1`. With the payments, `θ₁` gets `0 + 2 = 2` from truth and `1 + 0 = 1` from lying, while `θ₂` gets `3 + 0 = 3` from truth and `0 + 2 = 2` from lying. The transfer `v(o*)` is what aligns the agent with `g`.

**9.3 (falsification: off the promise).** Keep `u` and supply `g(θ₁, ·) = (2, 2)` and `g(θ₂, ·) = (2, 5)`. Check the promise. Then run the construction anyway, paying the row-local transfer `π(θ) = g(θ, o*(θ)) − u(θ, o*(θ))`, and test DSIC.

*Answer.* `g − u` at `b` is `1` for `θ₁` and `2` for `θ₂`, so `g` is not generalized social welfare and the check fails. Running the construction anyway: `o*(θ₁) = a` (a tie, so the first index wins) with `π = 2 − 0 = 2`, and `o*(θ₂) = b` with `π = 5 − 3 = 2`. Then `θ₁` gets `0 + 2 = 2` from truth and `u(θ₁, b) + 2 = 3` from reporting `θ₂`, so the construction is manipulable. The promise must be checked or stated. A decision procedure that checks it answers "no" here at every threshold. That "no" is an arithmetic rejection outside the promise, not an answer to the economic question on this table. The constant rule `a` with no payment is truthful and reaches objective `2` (both types score `2` at `a`), so for every threshold up to `2` the yes-predicate holds while the procedure rejects. The two agree only under the promise.

**9.4 (derivation: bit model).** Explain why "there are only `|T||O|` variables" and "an argmax exists" are not polynomial-time proofs.

*Answer.* The first counts variables, not running time. The second is a nonconstructive existence claim. Neither bounds the bit length of the intermediate numbers. The argument above does: lengths stay `O(L²)` and the number of operations is `O(|T||O|)`. Even so, the conclusion is about a stated bit-cost model.

**9.5 (extension: from raw bits).** Encode the instance of 9.1 (threshold `5/2`) as one bit string `w` as in the lesson.
(a) What does the procedure answer on `w`, and on the same code with threshold `3`?
(b) Keep the tables, replace the prior by the signed weights `(−1, 2)` (they sum to one, but one is negative, so they are not a prior) and set the threshold to `5`. Is the arithmetic decision the same as the economic question?

*Answer.* (a) Both strings are codes of well-formed instances of the declared shape, so the decoder recovers them and the procedure returns their arithmetic decisions: `true` at threshold `5/2` (the value is `5/2`, as in 9.1) and `false` at threshold `3`.
(b) No. The arithmetic decision compares the weighted value `−1·2 + 2·3 = 4` of the row-wise maximizer with `5` and answers `false`. But the constant rule `b` with no payment is nonmanipulable (both types get the same outcome and payment whatever they report) and reaches weighted objective `−1·1 + 2·3 = 5`. A negative weight rewards giving that type a worse outcome, so the row-wise maximizer is no longer optimal. The decoder accepted the string because it checks only shape and positive denominators. The equivalence with the economic question needs nonnegative weights; reading the value as an expectation also needs them to sum to one.

## Independent problem

Outcomes are `O = {0,1}^m` and are given implicitly, with `v` computed by a Boolean circuit of size polynomial in `m`. Why does the theorem not give a polynomial-time algorithm?

*Answer key.* `|O| = 2^m` is exponential in the input length, so the scan is exponential. The theorem assumes explicit tables [CS, footnote 3]. A succinct objective is outside its hypotheses, and computing `argmax_o g(θ, o)` may itself be hard.

## Boundary

The theorem needs one agent, explicit tables, generalized social welfare, quasilinear payments of any sign and no IR constraint. It does not cover revenue objectives, participation constraints or succinct representations.

## Formal statements

- Lesson: [`mechanism_isNonmanipulable`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L289) (Lean theorem), [`objective_le_chosen`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L272) (Lean theorem), [`expectedValue_le_chosen`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L297) (Lean theorem), [`lottery_le_chosen`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesLotteries.lean#L42) (Lean theorem), [`samdDecide_eq_true_iff`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L314) (Lean theorem), [`checkGeneralizedWelfare_iff`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L355) (Lean theorem), [`recoverV_eq`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L344) (Lean theorem), [`samdDecideG_eq_true_iff`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L393) (Lean theorem), [`isNonmanipulable_iff_isDominantStrategyIncentiveCompatible`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L412) (Lean theorem), [`rowsT_time`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L482) (Lean theorem), [`mechanismT_time`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L507) (Lean theorem), [`serialDecideT_ret`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean#L711) (Lean theorem), [`serialDecideT_eq_true_iff`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean#L741) (Lean theorem), [`serialDecideT_time_le`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean#L896) (Lean theorem), [`serialMechanismT_ret`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean#L753) (Lean theorem), [`decodeT_encode`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L114) (Lean theorem), [`decodeT_sound`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L152) (Lean theorem), [`decideBitsT_eq_true_iff`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L236) (Lean theorem), [`decideBitsT_time_le`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L254) (Lean theorem), [`mechanismBitsT_time_le`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L290) (Lean theorem), [`samdDecideT_time`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L520) (Lean theorem), [`bitDecideT_time_le_inputBits`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/BitCost.lean#L765) (Lean theorem). Note: expectedValue_le_chosen compares deterministic outcome maps; lottery_le_chosen proves the averaging step for randomized rules. Cost results are for declared TimeM cost models (unit-cost counts; random-access bit cost; serial read/copy cost <= 3000(S+2)^5 for instances of the declared shape, S the structural size; <= 3001(|w|+2)^5 on every bit string w). No Turing-machine or tape simulation is proved; do not call it Turing P.
- Exercise 9.1: [`inst`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L28) (Lean definition, local to its test module; reuse needs `import all`), [`GeneralizedWelfare test, line 43`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L43) (kernel-checked test), [`GeneralizedWelfare test, line 60`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L60) (kernel-checked test), [`ObjectiveTable test, line 46`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/ObjectiveTable.lean#L46) (kernel-checked test).
- Exercise 9.2: [`GeneralizedWelfare test, line 75`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L75) (kernel-checked test), [`GeneralizedWelfare test, line 82`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L82) (kernel-checked test).
- Exercise 9.3: [`GeneralizedWelfare test, line 105`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L105) (kernel-checked test), [`GeneralizedWelfare test, line 123`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L123) (kernel-checked test), [`GeneralizedWelfare test, line 100`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L100) (kernel-checked test), [`ObjectiveTable test, line 58`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/ObjectiveTable.lean#L58) (kernel-checked test).
- Exercise 9.4: [`addQT_len`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/BitCost.lean#L364) (Lean theorem), [`mulQT_len`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/BitCost.lean#L375) (Lean theorem), [`addQT_time_le`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/BitCost.lean#L392) (Lean theorem), [`serialDecideT_time_le`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialRead.lean#L896) (Lean theorem), [`decideBitsT_time_le`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L254) (Lean theorem), [`inputBits_le_length`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L195) (Lean theorem), [`length_le_inputBits`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L207) (Lean theorem). Note: Bit lengths and costs in declared cost models: random-access arithmetic, and serial reading with loop control, recursion index frames and list head pointers unpaid. Not a Turing-machine count.
- Exercise 9.5: [`GeneralizedWelfare test, line 131`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare.lean#L131) (kernel-checked test), [`decideBitsT_encode`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L228) (Lean theorem), [`decideBitsT_eq_true_iff`](../../../CSLibExt/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/SerialBits.lean#L236) (Lean theorem), [`ex9_5a`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesBits.lean#L66) (Lean theorem), [`ex9_5c`](../../../CSLibExtTest/Algorithms/Lean/MechanismDesign/GeneralizedWelfare/CourseExercisesBits.lean#L82) (Lean theorem).
- Independent problem: a discussion exercise; no formal statement is intended.
