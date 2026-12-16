# No arbitrage is stable under weak approximation from inside the support

In the setting of the [one-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md), let $P_N \Rightarrow P$ weakly with the support of each $P_N$ contained in the support of $P$. Then $\mathrm{NA}(P)$ holds if and only if $\mathrm{NA}(P_N)$ holds for all large $N$.

## Depends on

- [One-period superhedging price of a return distribution](one-period-superhedging-price-of-a-return-distribution.md)

## Proof route

$\mathrm{NA}(P)$ holds exactly when $\mathbf 1$ lies in the relative interior of the convex hull of the support of $P$. If it does, finitely many support points of $P$ whose convex hull contains a small relative ball around $\mathbf 1$ can be perturbed within small balls in the affine hull, and weak convergence with supports inside the support of $P$ gives each such ball positive $P_N$-mass for large $N$, so $\mathbf 1$ is in the relative interior for $P_N$ too. Conversely, an arbitrage $H$ for $P$ satisfies $H(r - \mathbf 1) \ge 0$ on the support of $P$, and the open set $\{H(r - \mathbf 1) > 0\}$ has positive $P_N$-mass for large $N$.

## Sources

- J. Obłój and J. Wiesel, "Robust estimation of superhedging prices", *The Annals of Statistics* 49(1):508–530, 2021, <https://doi.org/10.1214/20-AOS1966>, read from arXiv:1807.04211v3, whose arXiv comment states that it merges the paper to appear in the journal with its online supplement: Section 2.1, Proposition 2.4; Appendix A, the proof of Proposition 2.4.
