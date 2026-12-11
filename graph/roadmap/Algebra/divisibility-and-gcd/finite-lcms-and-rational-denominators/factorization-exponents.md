# Factorization exponents of a finite lcm

Let $S\subseteq J$ be finite, and let $f:J\to\mathbb N$ satisfy $f(i)\ne0$ for each $i\in S$. Put $L=\operatorname{lcm}_{i\in S} f(i)$. For a positive integer $m$ and any $p\in\mathbb N$, let $e_p(m)$ be the exponent at index $p$ in the prime factorization of $m$, taken to be zero when $p$ is not prime.

Then, for every $p\in\mathbb N$,

$$e_p(L)=\max_{i\in S}e_p(f(i)).$$

For $S=\varnothing$ the maximum in this formula is taken to be zero and $L=1$. There is no restriction on the entries outside $S$.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.3, printed p. 11, for the maximum of the prime exponents in the lcm of a list of integers. The conventions for nonprime indices and the empty maximum are not attributed to this passage.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.factorization_lcm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/FinsetLemmas.lean#L43 "Finset.factorization_lcm").
