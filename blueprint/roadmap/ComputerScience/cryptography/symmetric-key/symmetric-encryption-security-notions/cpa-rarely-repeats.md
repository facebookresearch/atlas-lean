# CPA-secure ciphers rarely repeat ciphertexts

**CPA-secure ciphers rarely repeat ciphertexts** (Boneh and Shoup, Exercise 5.12).

1. Let `S` be a correct (`SymmEncScheme.Correct`) private-key encryption scheme on the `n`-bit
   messages `BitVec n`, with keys in any type and ciphertexts in a type with decidable equality,
   and let `A` be a repeated-ciphertext adversary (`RepeatAdversary`), with coins in any type,
   making at most `q` encryption queries along every path. Then the probability that `A` obtains
   two equal ciphertexts in the repeated-ciphertext game `repeatGame` is at most
   `CPAadv[B] + C(q, 2) / 2 ^ n`. Here `B = A.toLRCPA q` is the reduction that draws `q`
   independent uniform `n`-bit messages `ρ 0, …, ρ (q - 1)` up front, answers the query of `A`
   number `j`, a message `m`, by the left-or-right query `(m, ρ j)`, and outputs `0` iff two of the
   answers are equal; and `CPAadv[B] = |Pr[W₀] - Pr[W₁]|` is its advantage in the
   multi-challenge left-or-right CPA experiment `lrCpaExp` (Attack Game 5.2), `W_b` being the
   event that `B` outputs `1` in Experiment `b`.
2. Let `S n` be a correct private-key encryption scheme on the `ℓ n`-bit messages `BitVec (ℓ n)`
   for every `n`, with keys in any types and ciphertexts of decidable equality, such that
   `2 ^ (-ℓ n)` is negligible (`NegligibleAdv`). Let a class of admissible families of
   repeated-ciphertext adversaries with coins in `R n` and a class of admissible families of CPA
   adversaries (`CPAAdversary`) with coins in `(R n × (ℕ → BitVec (ℓ n))) × ℕ` be given such that
   every admissible family `A` of repeated-ciphertext adversaries has a polynomial `p` with natural
   coefficients for which every `A n` makes at most `p n` queries along every path and the family
   of the hybrid reductions `((A n).toLRCPA (p n)).toCPA (p n + 1)` (`LRCPAAdversary.toCPA`) is
   admissible. If every admissible family of CPA adversaries has negligible CPA advantage
   (`cpaAdvantage`, the guessing advantage in the CPA indistinguishability experiment `cpaGame`),
   then every admissible family of repeated-ciphertext adversaries obtains two equal ciphertexts
   with negligible probability.

Exercise 5.12 asks for the bound `2 ε` in place of the bound of part 1, `ε` being the CPA
advantage of a reduction built from `A`.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Exercise 5.12 and Section 5.3, Attack Game 5.2.
