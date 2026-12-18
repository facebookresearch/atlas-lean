# Janson and Kersting's central limit theorem for the total external length of Kingman's coalescent

The total length of the external branches of Kingman's coalescent tree on $n$ leaves has mean exactly $2$, and its fluctuations are Gaussian on the scale $\sqrt{4\log n/n}$.

Let $n \ge 2$ and let $\Pi^{(n)}$ be Kingman's $n$-coalescent, in which every pair of blocks merges at rate $1$. An external branch is the edge of the genealogical tree ending at a leaf; let $L_n^{\mathrm{ext}}$ be the sum of the lengths of the $n$ external branches.

**Theorem (Janson and Kersting, 2011).** As $n \to \infty$,

$$
\sqrt{\frac{n}{4\log n}}\,\bigl(L_n^{\mathrm{ext}} - 2\bigr) \xrightarrow{\ d\ } \mathcal N(0,1).
$$

Here $\mathbb E[L_n^{\mathrm{ext}}] = 2$ for every $n \ge 2$, so the centring is exact. The normalisation is not the actual variance: Janson and Kersting note that $\operatorname{Var}(L_n^{\mathrm{ext}}) \sim 8\log n/n$, twice the normalising $4\log n/n$, because rare long external branches inflate the variance without affecting the Gaussian limit. Convergence of variances therefore does not follow from the distributional limit.

## Depends on

- [Kingman's coalescent](../../coalescents/merger-rate-dirac-zero.md)
- [External Length](../../coalescents/external-length.md)

## Proof depends on

- [Generator of Kingman's block-counting process](../../ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md)
- [Martingale central limit theorem for bounded increments](../../../../Probability/central-limit-theorems/martingale-central-limit-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Kingman's $n$-coalescent, its embedded block-counting chain and the definition of external branches.
2. Representation of $L_n^{\mathrm{ext}}$ through the times at which singleton blocks are absorbed, and the exact identity $\mathbb E[L_n^{\mathrm{ext}}] = 2$.
3. A truncation of the rare long external branches, a martingale decomposition of the truncated length with conditional variance asymptotic to $4\log n/n$, and a martingale central limit theorem.
4. The separate computation $\operatorname{Var}(L_n^{\mathrm{ext}}) \sim 8\log n/n$, showing that the truncated part carries asymptotically half of the variance.

## Sources

- [Janson and Kersting, *On the Total External Length of the Kingman Coalescent*, Electronic Journal of Probability (2011)](https://doi.org/10.1214/ejp.v16-955)
