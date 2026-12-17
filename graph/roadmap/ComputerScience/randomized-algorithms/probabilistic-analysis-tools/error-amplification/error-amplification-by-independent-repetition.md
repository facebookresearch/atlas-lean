# Error amplification by independent repetition

Let $A$ be a randomized algorithm for a decision problem. If $A$ has one-sided error of RP type (it never accepts a no-instance and rejects a yes-instance with probability at most $\delta < 1$), then accepting when at least one of $k$ independent runs accepts gives error at most $\delta^k$; dually for coRP-type error, accepting when all $k$ runs accept gives error at most $\delta^k$. If $A$ errs with probability at most $1/2 - \varepsilon$ on every input, then the majority vote of $k$ independent runs errs with probability at most $e^{-2\varepsilon^2 k}$ by Hoeffding's inequality. A Las Vegas algorithm with expected running time $T$, stopped after $2T$ steps, finishes with probability at least $1/2$ by Markov's inequality.

## Depends on

- [Las Vegas and Monte Carlo algorithms](../las-vegas-and-monte-carlo-algorithms-in-machine-models.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Independent repetition of an algorithm that errs only on no-instances](repetition-of-an-algorithm-that-errs-only-on-no-instances.md)
- [Majority failure le](../majority-failure-le.md)
- [Hoeffding lower-tail bound for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-binomial-lower-tail.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)

## Expansion

This page becomes ready once these prerequisites are stated:

- The clause on error of RP type for every $\delta < 1$ and every number $k$ of runs. No source read states it. [Independent repetition of an algorithm that errs only on yes-instances](repetition-of-an-algorithm-that-errs-only-on-yes-instances.md) states the case $\delta = 1/2$ with $k = p(n)$ runs for a polynomial $p$ (Vadhan, p. 19), and Valiant and Wootters state only the coRP-type clause (p. 3). Leads: Mitzenmacher and Upfal (not read; unverified); the published Arora–Barak, Section 7.4.1 (not read; unverified), whose 2007 web draft states the polynomial form as Theorem 7.12 without proof.
- The clause on a Las Vegas algorithm stopped after $2T$ steps. No source read states it. The declarations `Cslib.Algorithms.Lean.RandomizedConversion.lasVegas_to_monteCarlo` and `Cslib.Algorithms.Lean.RandomizedConversion.timeout_error_mul_le` bound the error of the truncated algorithm, not the probability that it finishes. Leads: Mitzenmacher and Upfal (not read; unverified); the published Arora–Barak, Section 7.4.2 (not read; unverified), whose 2007 web draft states the constant 100.

## Sources

- A. Gupta, *Advanced Algorithms*, lecture notes for CMU 15-850, Fall 2020, <https://www.cs.cmu.edu/~15850/notes/cmu850-f20.pdf>, Chapter 10: Theorem 10.5 (Markov's inequality, p. 119) and Theorem 10.8 (Hoeffding's inequality, p. 122)
- M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press, 2017 (not read; unverified)
- G. Valiant, updated by M. Wootters, *CS265/CME309: Randomized Algorithms and Probabilistic Analysis*, Lecture 1, Stanford University, notes dated January 3, 2022, <https://web.stanford.edu/class/archive/cs/cs265/cs265.1224/Lectures/Lecture1/l1.pdf>, Section 2: the coRP-type clause with $\delta = 1 - p$ (p. 3) and Lemma 2.2, the majority vote of $t$ runs of an algorithm correct with probability $1/2 + \varepsilon$ (p. 4)
- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7 (1–3) (2011), 1–336, doi:10.1561/0400000010, Section 2.2.2, p. 19 (error reduction for RP by independent repetition) and Section 2.2.3, p. 22 (Lemma 2.20, Markov's inequality)
