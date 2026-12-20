# Strictly semistable formal model and higher-dimensional dual complex

A strictly semistable formal scheme $\mathfrak{X}$ over $K^\circ$ is locally étale over $\operatorname{Spf} K^\circ\langle T_0, \dots, T_d \rangle / (T_0 \cdots T_r - \varpi)$, and its special fiber determines a metric dual intersection simplicial complex $\Delta(\mathfrak{X}_s)$.

Let $(K, |\cdot|)$ be a complete nontrivially valued non-Archimedean field with valuation ring $R = K^\circ$ and valuation $v = -\log|\cdot|$. An admissible formal $R$-scheme $\mathfrak{X}$ is **strictly semistable** (or **strictly polystable** when allowing products of such equations) if locally on $\mathfrak{X}$ there exists an étale morphism to a standard model

$$\operatorname{Spf}\!\left( R\langle T_0, \dots, T_d \rangle / (T_0 \cdots T_r - \varpi) \right)$$

with $0 \le r \le d$ and $\varpi \in K^{\circ\circ} \setminus \{0\}$, and every irreducible component $D_i$ of $\mathfrak{X}_s$ (and every connected component of each nonempty intersection $D_I = \bigcap_{i \in I} D_i$) is smooth.

The **dual intersection complex** $\Delta(\mathfrak{X}_s)$ is the simplicial (or $\Delta$-) complex whose $r$-simplices correspond to connected components $S$ of $r + 1$-fold intersections $D_{i_0} \cap \cdots \cap D_{i_r}$ of distinct irreducible components of $\mathfrak{X}_s$, with face inclusions opposite to closed-stratum inclusions. Each $r$-simplex attached to a stratum with local parameter $\varpi$ inherits the canonical simplex metric

$$\Delta_r(\varpi) = \left\{ (u_0, \dots, u_r) \in \mathbb{R}_{\ge 0}^{r+1} : u_0 + \cdots + u_r = v(\varpi) \right\}.$$

## Depends on

- [Admissible formal model and Raynaud generic fiber](admissible-formal-model-and-generic-fiber.md)
- [Reduction map to the special fiber](reduction-map-to-special-fiber.md)
- [Dual intersection graph and edge lengths of a semistable model](dual-intersection-graph-and-edge-lengths.md)

## Proof depends on

None.

## Sources

- Vladimir G. Berkovich, *Smooth $p$-adic analytic spaces are locally contractible*, Inventiones Mathematicae 137 (1999), 1–84 ([doi:10.1007/s002220050323](https://doi.org/10.1007/s002220050323)), Section 2 and Section 4, pp. 8–16 and 28–34.
