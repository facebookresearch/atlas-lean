# Berkovich skeleton and strong deformation retraction for strictly semistable models

For any strictly semistable (or polystable) formal scheme $\mathfrak{X}$ over $K^\circ$, the dual intersection complex $|\Delta(\mathfrak{X}_s)|$ embeds canonically as a closed skeleton $S(\mathfrak{X}) \hookrightarrow \mathfrak{X}_\eta$ that is a strong deformation retract of $\mathfrak{X}_\eta$.

Let $(K, |\cdot|)$ be a complete nontrivially valued non-Archimedean field and let $\mathfrak{X}$ be a strictly semistable (more generally, polystable) formal scheme over $K^\circ$ with generic fiber $\mathfrak{X}_\eta$ and dual intersection complex $\Delta(\mathfrak{X}_s)$. Then:

1. (**Canonical embedding of the dual complex.**) There is a canonical closed topological embedding $\iota : |\Delta(\mathfrak{X}_s)| \hookrightarrow \mathfrak{X}_\eta$ whose image $S(\mathfrak{X})$ (the **Berkovich skeleton** of $\mathfrak{X}$) maps each point $u = (u_0, \dots, u_r) \in \Delta_r(\varpi)$ on a standard chart to the monomial valuation sending $\sum_\nu a_\nu T^\nu \mapsto \max_\nu |a_\nu| e^{-\nu \cdot u}$.
2. (**Strong deformation retraction.**) There is a canonical continuous homotopy $\Phi : \mathfrak{X}_\eta \times [0, 1] \to \mathfrak{X}_\eta$ such that $\Phi(\cdot, 0) = \operatorname{id}$, $\Phi(\mathfrak{X}_\eta, 1) = S(\mathfrak{X})$, $\Phi(x, t) = x$ for all $x \in S(\mathfrak{X})$ and $t \in [0, 1]$, and $\tau_{\mathfrak{X}} = \Phi(\cdot, 1)$ is a retraction commuting with the reduction map onto strata. In particular, $\mathfrak{X}_\eta$ is homotopy equivalent to $|\Delta(\mathfrak{X}_s)|$.

## Depends on

- [Strictly semistable formal model and higher-dimensional dual complex](strictly-semistable-formal-model-and-dual-complex.md)

## Proof depends on

- [Anticontinuity of the reduction map and divisorial Shilov points](anticontinuity-and-formal-fibers-of-reduction.md)
- [Strictly semistable formal model and higher-dimensional dual complex](strictly-semistable-formal-model-and-dual-complex.md)

## Sources

- Vladimir G. Berkovich, *Smooth $p$-adic analytic spaces are locally contractible*, Inventiones Mathematicae 137 (1999), 1–84 ([doi:10.1007/s002220050323](https://doi.org/10.1007/s002220050323)), Theorem 5.2, pp. 42–48.
- Vladimir G. Berkovich, *Smooth $p$-adic analytic spaces are locally contractible. II*, in *Geometric Aspects of Dwork Theory*, Vol. I, de Gruyter, 2004, pp. 293–370 ([doi:10.1515/9783110198133.1.293](https://doi.org/10.1515/9783110198133.1.293)), Section 4, pp. 316–328.
