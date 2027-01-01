# Root multiplicity after formal differentiation

Let $R$ be a commutative ring with identity, of characteristic zero and without zero divisors. For $a\in R$ and a nonzero polynomial $g\in R[X]$, let $m_a(g)$ be the largest integer $j\ge 0$ such that $(X-a)^j$ divides $g$. Set $m_a(0)=0$.

If $f\in R[X]$ satisfies $f(a)=0$ and $f'$ is its formal derivative, then

$$
m_a(f')=\max\{m_a(f)-1,0\}.
$$

This includes the zero polynomial, for which both sides are zero.

## Sources

- Mathlib, [`Polynomial.derivative_rootMultiplicity_of_root`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L153-L160), with the conventions of [`Polynomial.rootMultiplicity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L502-L507) and [`Polynomial.le_rootMultiplicity_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L563-L569).
