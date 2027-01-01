# Chebyshev polynomials at a hyperbolic cosine

Let $n$ be an integer and let $T_n$ be the [Chebyshev polynomial of the first kind](chebyshev-t.md) with real coefficients. Then $T_n(\cosh\theta) = \cosh(n\theta)$ for every real number $\theta$.

## Sources

- Y. Saad, [*Iterative Methods for Sparse Linear Systems*](https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf), 2nd ed., SIAM, 2003, §6.11.1, (6.110), p. 209, for $|t| \ge 1$ and $k \ge 0$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Chebyshev.T_real_cosh](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/Basic.lean#L172 "Polynomial.Chebyshev.T_real_cosh").
