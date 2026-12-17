# Evaluating a scaled polynomial at a scaled argument

Let $\varphi:A\to B$ be a unital homomorphism from a unital semiring $A$ to a commutative unital semiring $B$. Let $p\in A[X]$, $s\in A$ and $b\in B$. For a polynomial $q$ over $A$, let $q_\varphi$ denote the polynomial over $B$ obtained by applying $\varphi$ to its coefficients. Then

$$(S_s(p))_\varphi(\varphi(s)b)=\varphi(s)^d p_\varphi(b),$$

where $d$ is the natural degree of the original $p$ (zero for the zero polynomial). No injectivity condition on $\varphi$ or invertibility condition on $s$ is involved.

## Sources

- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for the substitution identity defining dilation over the complex numbers with nonzero scale.
- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), proof of Proposition 2.6, p. 28, for its use at a root of a monic polynomial in a field extension, taking a common denominator for the scale. Neither source asserts the arbitrary coefficient-map generality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.scaleRoots_eval₂_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L154 "Polynomial.scaleRoots_eval₂_mul").
