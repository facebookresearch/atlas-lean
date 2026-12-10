# Lie algebra

Let $R$ be a commutative ring. A *Lie algebra* over $R$ is an $R$-module $L$ together with a map $L \times L \to L$, $(x, y) \mapsto [x, y]$, called the *bracket*, such that for all $x, y, z \in L$ and $t \in R$:

- the bracket is additive in each argument: $[x + y, z] = [x, z] + [y, z]$ and $[x, y + z] = [x, y] + [x, z]$;
- $[x, x] = 0$;
- the Leibniz identity holds: $[x, [y, z]] = [[x, y], z] + [y, [x, z]]$;
- the bracket is compatible with scalars in its second argument: $[x, t y] = t [x, y]$.

The first three conditions, which do not mention $R$, say that $L$ with its addition and bracket is a *Lie ring*; the $R$-module structure has the same addition. Compatibility with scalars in the first argument is not listed among the conditions. No finiteness is assumed.

## Remarks

When $R$ is a field $k$, the source defines a Lie algebra over $k$ as a $k$-vector space with a $k$-bilinear bracket satisfying $[x, x] = 0$ and the Jacobi identity $[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0$, and notes that these give skew-symmetry, $[x, y] = -[y, x]$, and the Leibniz identity above.

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>, Chapter I, Definition 1.1, p. 11, and equations (2) and (3), p. 12.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`LieAlgebra`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basic.lean#L73 "LieAlgebra"), in `Mathlib.Algebra.Lie.Basic`, over a Lie ring, [`LieRing`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Basic.lean#L61 "LieRing").
