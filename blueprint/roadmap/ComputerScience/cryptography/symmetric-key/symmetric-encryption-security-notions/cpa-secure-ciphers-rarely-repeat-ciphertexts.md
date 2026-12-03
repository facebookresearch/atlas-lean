# CPA-secure ciphers rarely repeat ciphertexts

1. Let $S$ be a correct symmetric encryption scheme on $n$-bit messages, with keys in any set and ciphertexts in a set with decidable equality, and let $A$ be an adversary with an encryption oracle that makes at most $q$ queries along every run. Then the probability that $A$ obtains two equal ciphertexts is at most $\mathrm{CPAadv}[B] + \binom{q}{2}/2^n$. Here $B$ is the reduction that draws $q$ independent uniform $n$-bit messages $\rho_0, \dots, \rho_{q-1}$ in advance, answers the $j$-th query $m$ of $A$ by the left-or-right query $(m, \rho_j)$ and outputs $0$ if and only if two of the answers are equal, and $\mathrm{CPAadv}[B] = |\Pr[W_0] - \Pr[W_1]|$ is its advantage in the multi-challenge left-or-right CPA experiment, $W_b$ being the event that $B$ outputs $1$ in experiment $b$.
2. Let $S_n$ be correct symmetric encryption schemes on $\ell(n)$-bit messages, with ciphertexts of decidable equality, such that $2^{-\ell(n)}$ is negligible. Let a class of admissible families of repeated-ciphertext adversaries and a class of admissible families of CPA adversaries be such that every admissible family $(A_n)$ has a polynomial $p$ with natural coefficients for which every $A_n$ makes at most $p(n)$ queries along every run and the following family of single-challenge CPA adversaries is admissible: for each $n$, the reduction $B$ of part 1 for $A_n$ with $q = p(n)$, turned into a single-challenge adversary by the hybrid reduction that draws its challenge position uniformly from $0, \dots, p(n)$. If every admissible family of CPA adversaries has negligible CPA advantage, then every admissible family of repeated-ciphertext adversaries obtains two equal ciphertexts only with negligible probability.

## Remarks

Boneh and Shoup (Exercise 5.12, with the left-or-right experiment of Attack Game 5.2) take a CPA-secure cipher whose message space has at least two messages, all of the same length, that can be sampled uniformly at random efficiently, and ask to show that every efficient adversary with an encryption oracle obtains two equal ciphertexts, on any queries, only with negligible probability; the exercise asks for the bound $2\varepsilon$, $\varepsilon$ being the CPA advantage of a reduction built from the adversary, in place of the bound of part 1. The running time of $B$ exceeds that of the adversary by at most the time of sampling $q$ uniform $n$-bit messages and checking $q$ ciphertexts for a repetition; here efficiency is the admissibility of the families, and no running-time model is imposed.

For efficient adversaries, natural coefficients lose nothing: every polynomial is bounded on the naturals by one with natural coefficients (the absolute values of its coefficients, rounded up), and a reduction with polynomially many hybrids is still efficient.

## Proof sketch

The reduction answers each query by submitting the pair (query, independent uniform message) and outputs $0$ iff a repetition occurs. Under bit $1$ repeated ciphertexts would decrypt to two independent uniform messages being equal, which is unlikely; under bit $0$ the repetition probability is the adversary's.

## Sources

- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023, Exercise 5.12 and Attack Game 5.2.
