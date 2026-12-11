# The Hasse derivative of a monomial

Let $R$ be a unital semiring, $a\in R$, and $m,k\geq0$ integers. The order-$k$ Hasse derivative of $aX^m$ is

$$
D_k(aX^m)=
\begin{cases}
\binom{m}{k}aX^{m-k}, & k\le m,\\
0, & k>m.
\end{cases}
$$

No invertibility assumption on $a$ or on the binomial coefficient is needed.

## Sources

- Elena Grigorescu (lecture) and Enver Aman (notes), *CS 860: Topics in Coding Theory*, Lecture 18 (2025), §4, Definition 6, following display, and Proposition 7(1), p. 3.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [proved here](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L105 "Polynomial.hasseDeriv_monomial").
