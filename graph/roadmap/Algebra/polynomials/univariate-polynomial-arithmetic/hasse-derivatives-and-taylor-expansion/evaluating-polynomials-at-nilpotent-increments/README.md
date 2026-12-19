# Evaluating polynomials at nilpotent increments

Let $R$ be a commutative semiring with identity, $S$ a commutative ring with identity equipped with an $R$-algebra structure, and $P\in R[T]$ with formal derivative $P'$, both evaluated in $S$ through the given map $R\to S$ on coefficients. If $x,h\in S$ and $h^2=0$, then $P(x+h)=P(x)+P'(x)h$ in $S$.

## Idea

Expanding $P(x+h)$ term by term, every power $h^k$ with $k\ge2$ vanishes, so only the constant and linear terms survive; no factorial is divided by, so the formula holds in every characteristic. For a nilpotent increment that is not square-zero the formula can fail: over $\mathbb Z/8$, moving the input of $T^2$ from $0$ to $2$ changes the value by the nonzero nilpotent $4$. What survives, for commutative ring coefficients, is that a nilpotent difference of inputs gives a nilpotent difference of values, and that a unit value stays a unit.

## Statements

- [Exact first-order evaluation at a square-zero increment](square-zero-increment.md)
- [A nilpotent difference of inputs gives a nilpotent difference of polynomial values](nilpotent-difference.md)
- [A unit polynomial value stays a unit under a nilpotent change of input](unit-values.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [evaluation at a square-zero increment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L182-L190) and [evaluation at inputs with nilpotent difference](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Nilpotent.lean#L198-L213).
