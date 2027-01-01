# Root multiplicity in a product

Let $R$ be an integral domain, let $a\in R$, and let $f,g\in R[X]$ satisfy $fg\ne 0$. For a nonzero polynomial $h\in R[X]$, write $m_a(h)$ for the largest integer $k\ge 0$ such that $(X-a)^k$ divides $h$. Then

$$
m_a(fg)=m_a(f)+m_a(g).
$$

## Sources

- Mathlib, [`Polynomial.rootMultiplicity_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/RingDivision.lean#L306).
