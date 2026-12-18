# Root multiplicity under differentiation

Let $R$ be a commutative ring with identity, of characteristic zero and without zero divisors. If $a\in R$ is a root of $p\in R[X]$, then its multiplicity in the formal derivative is

$$
m_a(p')=m_a(p)-1.
$$

Here $m_a(f)$ for nonzero $f$ is the largest $k\ge 0$ for which $(X-a)^k$ divides $f$. Set $m_a(0)=0$ and take subtraction in the natural numbers, truncated at zero.

## Sources

- Mathlib, [`Polynomial.derivative_rootMultiplicity_of_root`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/FieldDivision.lean#L155-L160), with [`Polynomial.le_rootMultiplicity_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L563-L564) and [`Polynomial.rootMultiplicity_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L528-L529). See also [`Polynomial.IsRoot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Eval/Defs.lean#L352-L353) and [`Polynomial.rootMultiplicity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L502-L505).
