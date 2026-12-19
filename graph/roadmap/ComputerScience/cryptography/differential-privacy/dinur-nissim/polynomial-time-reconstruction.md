# Polynomial-time reconstruction from subset sums

Let $n$ be a positive integer, $d \in \{0,1\}^n$ and $E(n) \ge 0$ a real error bound with $E(n)=o(\sqrt n)$. For mechanisms that always answer subset-sum queries with distortion at most $E(n)$, Dwork and Roth (§8.3) credit Dinur and Nissim with a polynomial-time reconstruction attack using $O(n(\log n)^2)$ queries.

The target is a single adversary running in time polynomial in $n$ that, for every $d$ and each fixed $\varepsilon>0$, returns a binary word differing from $d$ in fewer than $\varepsilon n$ coordinates except with negligible probability over the randomness of both the mechanism and the adversary.

## Expansion

- Specify a probabilistic oracle Turing machine on unary input $1^n$ with a stateful randomized mechanism, counting each call as one step and fixing how queries, answers and the error bound are encoded.
- Check the choice of $n(\log n)^2$ independent uniform subsets (including the integer query count) and the rule for choosing $x \in [0,1]^n$ with $|\sum_{i\in q} x_i-r_q|\le E(n)$ for each sampled query $q$ and its response $r_q$.
- State the disqualifying lemma separately, checking the use of [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md) for the centered partial sums.
- Justify a polynomial bound in $n$ on the [Encoding size of a linear program](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/encoding-size-of-a-linear-program.md) before applying [Linear programs are solvable in polynomial time](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md).
- Verify the success guarantee for the rule that outputs $1$ exactly when $x_i>1/2$, and state the resulting obstruction to distortion $o(\sqrt n)$ against efficient adversaries.

## Depends on

- [Binary word](../word.md)
- [Subset-sum query](../subset-sum-query.md)
- [Distortion](../has-distortion.md)
- [Negligible advantage](../../security-games/asymptotic-security/negligible-adv.md)
- [Efficient adversaries](../../security-games/asymptotic-security/efficient-adversaries.md)
- [Probabilistic polynomial-time Turing machines](../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Polynomial time with an oracle](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [Evaluation of an oracle machine with adaptive queries](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/eval-oracle.md)
- [Probabilistic oracle program and its semantics against a stateful handler](../../security-games/probabilistic-oracle-programs/probabilistic-oracle-program.md)

## Proof depends on

- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- [Linear programs are solvable in polynomial time](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)

## Sources

- C. Dwork and A. Roth, [*The Algorithmic Foundations of Differential Privacy*](https://www.cis.upenn.edu/~aaroth/Papers/privacybook.pdf), Foundations and Trends in Theoretical Computer Science 9(3–4), 2014, §8.1, p. 159 (queries and distortion), and §8.3, p. 170 (attribution, noise threshold, query count and polynomial time).
- I. Dinur and K. Nissim, [*Revealing information while preserving privacy*](https://doi.org/10.1145/773153.773173), PODS 2003, pp. 202–210, notation for negligible functions, Definitions 2 and 3 and Theorem 1, p. 204, Theorem 3, its proof and Lemma 4, p. 205, and Appendix A, p. 209 (not read; unverified).
