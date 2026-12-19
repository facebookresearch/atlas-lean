# Finite-measure formulation of multilinear Kakeya

**Lemma (Bennett–Carbery–Tao, Section 2, equations (10)–(11)).** Let $d\geq 2$, $d/(d-1)\leq r\leq\infty$, and $\beta\geq 0$. The tube-counting estimate $K^*(1\times\cdots\times 1\to r;\beta)$ holds if and only if there is a constant $C$ such that for every $0<\delta\leq 1$, all transversal families $\mathcal T_1,\ldots,\mathcal T_d$ of $\delta$-tubes in $\mathbb R^d$, and every assignment of a finite Borel measure $\mu_{j,T}$ to each $T\in\mathcal T_j$,

$$
\left\|\prod_{j=1}^d\left(\sum_{T\in\mathcal T_j}\mathbf 1_T*\mu_{j,T}\right)\right\|_{L^{r/d}(\mathbb R^d)}
\leq C\delta^{-\beta}\prod_{j=1}^d\left(\delta^{d/r}\sum_{T\in\mathcal T_j}\|\mu_{j,T}\|_{\mathrm{TV}}\right).
$$

Here $(\mathbf 1_T*\mu)(x)=\int\mathbf 1_T(x-y)\,d\mu(y)$ and $\|\mu\|_{\mathrm{TV}}$ is the total variation mass. The constant is uniform in the scale, families and measures. For $r=\infty$, use the essential supremum and set $\delta^{d/r}=1$.

## Depends on

- [Multilinear Kakeya estimates with scale loss](multilinear-kakeya-scale-loss.md)

## Sources

- J. Bennett, A. Carbery and T. Tao, *On the multilinear restriction and Kakeya conjectures*, Acta Math. **196** (2006), 261–302, Section 2, equations (10)–(11) and the density observation between them, p. 269. [DOI: 10.1007/s11511-006-0006-4](https://doi.org/10.1007/s11511-006-0006-4).
