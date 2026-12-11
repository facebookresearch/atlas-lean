# Soundness and precision of Granger local decreasing iteration

Every iterate of Granger's local decreasing iteration preserves exact concretization while descending monotonically above the optimal reduced product, and converges in finitely many steps whenever the product domain has no infinite descending chains.

Let $\hat\rho = (\rho_1, \rho_2)$ be a [Granger local reduction operator](granger-reduction-operator.md) on $A_1 \times A_2$ for Galois connections $(\alpha_1, \gamma_1)$ and $(\alpha_2, \gamma_2)$ over a complete lattice $C$, and let $\rho = \alpha_\times \circ \gamma_\times$ be the optimal reduction operator of the [reduced product](reduced-product-galois-insertion.md). For every $(a_1, a_2) \in A_1 \times A_2$, let $x_0 = (a_1, a_2)$ and $x_{k+1} = \hat\rho(x_k)$. Then:

1. **Monotone descent bounded below by $\rho$.** For every $k \in \mathbb{N}$,

$$
\rho(a_1, a_2) \le_\times x_{k+1} \le_\times x_k \le_\times (a_1, a_2).
$$

2. **Exact concretization invariance.** For every $k \in \mathbb{N}$, $\gamma_\times(x_k) = \gamma_\times(a_1, a_2)$; consequently, halting the iteration at any finite step $k$ yields a sound refinement of $(a_1, a_2)$.
3. **Limit and finite termination.** The greatest lower bound $x_\infty = \bigsqcap_{k \in \mathbb{N}} x_k$ satisfies $\rho(a_1, a_2) \le_\times x_\infty$ and $\gamma_\times(x_\infty) = \gamma_\times(a_1, a_2)$. If $A_1 \times A_2$ satisfies the descending chain condition (or if $\hat\rho$ is idempotent), then $x_k$ stabilizes in finitely many steps at the greatest fixed point of $\hat\rho$ below $(a_1, a_2)$.

## Depends on

- [Granger local reduction operator](granger-reduction-operator.md)
- [Reduced product forms a Galois insertion](reduced-product-galois-insertion.md)

## Proof depends on

- [Granger local reduction operator](granger-reduction-operator.md)
- [Reduced product forms a Galois insertion](reduced-product-galois-insertion.md)

## Sources

- P. Granger, "Improving the results of static analyses of programs by local decreasing iterations", *FSTTCS 1992*, LNCS 652, Springer, 1992, pp. 68–79, Sections 3–4, <https://doi.org/10.1007/3-540-56287-7_95>
- P. Cousot, *Principles of Abstract Interpretation*, MIT Press, 2021, Part V
