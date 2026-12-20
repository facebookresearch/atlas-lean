# Two zeros in the unit disc and an outer radius for a quartic

For the complex polynomial

$$P(z)=z^4+12z^3+24z^2+4z+6,$$

exactly two zeros lie in $|z|<1$, counting multiplicity. All four zeros satisfy $|z|\le46$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the polynomial has degree four and leading coefficient one.
- [Number of zeros in the open unit disc](../../../zeros-of-polynomials/zeros-of-random-sign-polynomials/disc-root-count.md): the inner count uses the open disc and counts polynomial roots with multiplicity.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the radii are measured with the complex modulus. The norm triangle inequality and multiplicativity of the modulus give the two boundary estimates.

## Proof depends on

- [Meromorphic Order At eval](../../meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval.md): put $Q(z)=z^4+24z^2=z^2(z^2+24)$. Its zero at the origin has order two, and its other two zeros, $\pm i\sqrt{24}$, are outside the unit circle. The other comparison polynomial $z^4$ has its only zero at zero, of order four.
- [Rouché's theorem on a disc](rouche-closed-ball.md): when $|z|=1$, $|P-Q|\le12+4+6=22$ while $|Q|\ge24-1=23$, so $Q$ and $P$ have the same count inside. On $|z|=R$ for $R=46+\varepsilon$, $\varepsilon>0$, we have $|P-z^4|\le12R^3+24R^2+4R+6\le46R^3<R^4$. This time the comparison counts four zeros inside $R$. Four exhaust the degree, and the estimate holds for every $\varepsilon>0$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=141), version 1.10 (November 5, 2026), §5.4, Example 5.4.5, printed p. 141; the holomorphic zero-count comparison is Corollary 5.4.3 on p. 139.
- Pinned Mathlib: [multiplicativity of complex modulus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Norm.lean#L75-L76) and [the degree bound for the multiset of polynomial roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L71-L80).
