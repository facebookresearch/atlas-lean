# Laurent coefficients from a log-modulus fibre

Fix $u\in\mathbb R^n$ with $n\ge 1$. Suppose $\sum_{k\in\mathbb Z^n} b_k z^k$ is absolutely convergent on the [log-modulus fibre](log-modulus-fibre.md) $T_u$ with sum $g$. For each $m\in\mathbb Z^n$,

$$
b_m=\frac{1}{(2\pi i)^n}\int_{T_u}g(z)\prod_{j=1}^n z_j^{-m_j-1}\,dz_1\cdots dz_n.
$$

The integral is the iterated circle integral with every coordinate circle traversed once counterclockwise, in the product orientation in the order $1,\ldots,n$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)

## Proof depends on

- [Weierstrass M-test: normal convergence implies uniform convergence](../../../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md)
- [Bounded convergence theorem](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Fourier monomials are orthonormal on the unit torus](../../../../../Physics/quantum-field-theory/free-scalar-field/fourier-monomial-orthonormality.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1, Theorem 6.4(3), equation (6.1), printed pp. 152–153, and the termwise integration in the proof of Proposition 6.9, printed p. 156. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
