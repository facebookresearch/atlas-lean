# Laurent coefficients from a log-modulus fibre

Fix $u\in\mathbb R^n$ with $n\ge 1$. Suppose $\sum_{k\in\mathbb Z^n} b_k z^k$ is absolutely convergent on $T_u$ with sum $g$. For each $m\in\mathbb Z^n$ the coefficient is

$$b_m=\frac{1}{(2\pi i)^n}\int_{T_u}g(z)\prod_{j=1}^n z_j^{-m_j-1}\,dz_1\cdots dz_n.$$

The integral is the iterated circle integral with every coordinate circle traversed once counterclockwise, in the product orientation in the order $1,\ldots,n$.

## Expansion

Parametrize the fibre by the product of the coordinate circles. Constancy of each monomial's modulus on the fibre gives a summable uniform bound. In angle coordinates the weight $dz_j/z_j$ becomes $i\,d\theta_j$; after normalisation the coefficient integral is an average of exponentials over a product of periods. Pass the sum through the integral, factor each lattice monomial into one-dimensional modes, and use the zero average of every nonconstant integer mode.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../../Analysis/sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1, Theorem 6.4(3), equation (6.1), and the termwise integration in the proof of Proposition 6.9, printed pp. 152–153, 156. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
