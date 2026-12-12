# A coefficient map cannot decrease multiplicity if the image polynomial is nonzero

Let $f:A\to B$ be a unital homomorphism of commutative rings, $p\in A[X]$, and $p_f\in B[X]$ the polynomial obtained by applying $f$ to each coefficient. Suppose $p_f\ne0$. For every $a\in A$,

$$m_a(p)\le m_{f(a)}(p_f),$$

where for a nonzero polynomial $q$, $m_c(q)$ is the largest $k\ge0$ such that $(X-c)^k$ divides $q$. The point need not be a root. Neither ring has to be a domain, and $f$ need not be injective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.le_rootMultiplicity_map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L933 "Polynomial.le_rootMultiplicity_map").
