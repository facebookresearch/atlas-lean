# Semantic security of Regev's cryptosystem from learning with errors

Consider [Regev's cryptosystem](regev-lwe-cryptosystem.md) with parameters $n$, $m = m(n)$, $p = p(n)$ and $\chi = \chi_n$ indexed by $n$. For $s \in \mathbb{Z}_p^n$ let $A_{s,\chi}$ be the distribution on $\mathbb{Z}_p^n \times \mathbb{Z}_p$ of the pair $(a, \langle a, s \rangle + e)$, with $a$ uniform and $e$ drawn from $\chi$ independently, and let $U$ be the uniform distribution on $\mathbb{Z}_p^n \times \mathbb{Z}_p$. An amount is non-negligible if it is at least $n^{-c}$ for some constant $c > 0$ and all sufficiently large $n$, so that it is not [negligible](../../security-games/asymptotic-security/negligible-adv.md).

Let $\varepsilon > 0$ be a constant and suppose that $m \ge (1 + \varepsilon)(n + 1)\log_2 p$. Suppose a [polynomial-time](../../security-games/asymptotic-security/efficient-adversaries.md) algorithm $W$, given a public key and a ciphertext, accepts with probabilities that differ by a non-negligible amount when the ciphertext encrypts $0$ and when it encrypts $1$, the probabilities being taken over the keys, the encryption and the coins of $W$. Then there are an algorithm $Z$, with access to samples of an unknown distribution and running in time polynomial in $n$, $m$ and $\log p$ (it takes $m$ samples and makes polynomially many calls to $W$), and a constant $c' > 0$ such that, for all sufficiently large $n$ and for at least a fraction $n^{-c'}$ of the secrets $s \in \mathbb{Z}_p^n$, the probabilities that $Z$ accepts when given samples of $A_{s,\chi}$ and when given samples of $U$ differ by at least $n^{-c'}$.

## Remarks

The source's claims beyond the statement above. For $\chi = \bar\Psi_\alpha$, the discretized periodic normal distribution of [Regev's parameter choice](regev-parameters-negligible-decryption-error.md), with $\alpha \in (0, 1)$ and $\alpha p > 2\sqrt{n}$, and for a prime $p$ bounded by a polynomial in $n$, Regev combines the lemma with the other results of the paper: such a $W$ gives a classical polynomial-time algorithm for LWE, and then, through [Regev's quantum worst-case to average-case reduction](../isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/regev-worst-case-reduction.md), efficient quantum algorithms for [$\mathrm{SIVP}$ and $\mathrm{GapSVP}$](../isogeny-and-lattice-foundations/worst-case-to-average-case-lattice-reductions/gapsvp-and-sivp.md) within $\tilde O(n/\alpha)$ and $O(n/\alpha)$ (Regev, §5, p. 33, using Theorem 3.1, p. 18). Peikert derives the security of the system from the [decision learning-with-errors assumption](learning-with-errors.md) with $m$ samples together with the statistical hiding of ciphertexts under a uniform public key (Peikert, §5.2.1, pp. 36–37).

## Depends on

- [Regev's LWE public-key cryptosystem](regev-lwe-cryptosystem.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)

## Proof depends on

- [Telling encryptions of 0 from uniform pairs suffices](telling-encryptions-of-zero-from-uniform-pairs-suffices.md)
- [A bounded function with a large mean is often large](a-bounded-function-with-a-large-mean-is-often-large.md): averaging over the secret, and then over the samples for a good secret
- [Centred bounded random variables are sub-Gaussian](../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/centred-bounded-random-variables-are-sub-gaussian.md): the indicators of acceptance in repeated runs
- [Tail bound for a sum of independent sub-Gaussian variables](../../../../Probability/concentration-inequalities/sub-gaussian-random-variables-and-tail-bounds/measure-sum-range-ge-le-of-i-indep-fun.md): the accuracy of the estimates of the two acceptance probabilities
- [Encryptions of 0 under a uniform public key are nearly uniform](encryptions-of-zero-under-a-uniform-key-are-nearly-uniform.md): the behaviour of $Z$ on uniform samples
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): the failure of either estimate

## Sources

- O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*, Journal of the ACM 56(6) (2009), Article 34, doi:[10.1145/1568318.1568324](https://doi.org/10.1145/1568318.1568324) (not read; unverified); read in arXiv:2401.03703v1, whose numbering and pages are used: Lemma 5.4, p. 34, and its proof, pp. 34–35, whose distinguisher $Z$ takes $m$ samples and makes polynomially many calls to an algorithm built from $W$ (p. 34), and where $m \ge (1 + \varepsilon)(n + 1)\log p$, with the logarithm to base $2$ as the bound $p^{n+1}/2^m$ in the proof needs; Claim 5.3 and its proof, p. 33, for random subset sums, presented there as an instance of the leftover hash lemma; the consequences for LWE and lattice problems, p. 33, with Theorem 3.1, p. 18; for the notation, §2: negligible functions and non-negligible amounts, pp. 12–13, distinguishers, p. 13, and the distributions $A_{s,\chi}$ and $U$, p. 15. <https://arxiv.org/abs/2401.03703v1>
- C. Peikert, *A decade of lattice cryptography*, Foundations and Trends in Theoretical Computer Science 10(4) (2016), 283–424, doi:[10.1561/0400000074](https://doi.org/10.1561/0400000074) (not read; unverified); read in the author's copy dated February 17, 2016: §5.2.1, pp. 36–37, for the security argument by hybrid experiments. <https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf>
