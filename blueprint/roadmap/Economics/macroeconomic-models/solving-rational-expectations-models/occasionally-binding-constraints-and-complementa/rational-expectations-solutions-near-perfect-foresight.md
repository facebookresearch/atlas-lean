# Rational expectations solutions near perfect foresight

In the [nonlinear model with regimes and forcing processes](nonlinear-model-with-regimes-and-forcing-processes.md), suppose that the known perfect-foresight policy
function $g^*$ solves the perfect-foresight equation (12) and satisfies the bounds of that page with $A = A^{(0,0)} < \infty$ and $B = B^{(0,0)} < \infty$. The page also assumes the following restrictions, which the source does not assume:

- *(L)* each equation is linear in its last argument, $f_{k,s,e}(x_0, x_1, x_2) = \tilde f_{k,s,e}(x_0, x_1) + Q_{k,s,e}x_2$, with $L(\tilde f_{k,s,e}) \le 1$ and $\lVert Q_{k,s,e}\rVert_2 \le 1$;
- *(D)* for every forcing process $\eta$ with $\lVert\eta\rVert_\infty \le \lambda$, each $g^{*(\eta)}_{k,s,e}$ maps $\mathcal D_{k,s}$ into $\mathcal D_{k,s+1}$;
- *(P)* the shock distribution $p$ has countable support, so that the integrals in (11) are sums.

**Theorem 3.** There exist $\gamma > 0$ and $\xi \in (0, 1)$ such that for all $\sigma, \delta \in [0, \xi)$ there is a policy function $g^{(\sigma,\delta)}$ that solves the model,
equation (11), satisfies the conditions of the linked page, and has

$$\lVert g^{(\sigma,\delta)} - g^*\rVert_\infty \le \gamma\max\{\sigma, \delta\} .$$

Here the conditions of the linked page are $\lVert g^{(\sigma,\delta)} - g^*\rVert_\infty \le \zeta$, $L(g^{(\sigma,\delta)}) < \infty$ and $A^{(\sigma,\delta)}, B^{(\sigma,\delta)} < \infty$.

The source states Theorem 3 for general equations, reducing to (L) by scaling and an augmented system. The page assumes (L), (D) and (P). The source's remarks on multiplicity of rational expectations solutions are not stated here.

## Depends on

- [Nonlinear model with regimes and forcing processes](nonlinear-model-with-regimes-and-forcing-processes.md)

## Proof depends on

- [Implicit function theorem by contraction](implicit-function-theorem-by-contraction.md)

## Sources

- T. D. Holden, "Existence and uniqueness of solutions to dynamic models with occasionally binding constraints", *The Review of Economics and Statistics* 105(6):1481–1499, 2023, <https://doi.org/10.1162/rest_a_01122>; read from the author-hosted online appendix accompanying the author's accepted manuscript, Appendix F, Theorem 3 (Restated) (appendix p.50), and Appendix H.6, Proof of Theorem 3 (appendix pp.71–82).
