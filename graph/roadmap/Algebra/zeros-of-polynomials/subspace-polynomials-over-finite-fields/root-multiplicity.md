# Root multiplicity of a polynomial

Let $R$ be a ring with identity, not necessarily commutative. For $a\in R$ and a nonzero polynomial $f\in R[X]$, the **root multiplicity** $m_a(f)$ is the least integer $r\ge 0$ for which there is no $g\in R[X]$ satisfying

$$
f=(X-a)^{r+1}g.
$$

For the zero polynomial the convention is $m_a(0)=0$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Polynomial.rootMultiplicity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L493-L507), with the [divisibility convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Divisibility/Basic.lean#L47-L61).
