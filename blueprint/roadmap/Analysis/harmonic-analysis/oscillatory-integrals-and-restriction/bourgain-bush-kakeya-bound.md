# Bourgain bush argument and Kakeya dimension lower bound

Bourgain's geometric bush argument bounds the volume of any union of direction-separated $\delta$-tubes in $\mathbb{R}^d$ ($d \ge 2$) from below, implying Hausdorff dimension at least $(d+1)/2$ for every $d$-dimensional Euclidean Kakeya set.

Let $d \ge 2$ and $\delta \in (0, 1/2]$. Suppose $\mathcal{T}$ is a finite collection of cylindrical tubes $T \subset \mathbb{R}^d$ of cross-sectional radius $\delta$ and length $1$ whose unit direction vectors $\omega_T \in \mathbb{S}^{d-1}$ are $\delta$-separated, meaning $|\omega_T - \omega_{T'}| \ge \delta$ for distinct $T, T' \in \mathcal{T}$.

Then there exists a constant $c_d > 0$ depending only on $d$ such that the $d$-dimensional Lebesgue measure of the union satisfies

$$\left| \bigcup_{T \in \mathcal{T}} T \right| \ge c_d |\mathcal{T}|^{1/2} \delta^{d-1}.$$

In particular, when $\mathcal{T}$ is a maximal $\delta$-separated family ($|\mathcal{T}| \asymp_d \delta^{-(d-1)}$), the union has volume at least $c_d' \delta^{(d-1)/2} = c_d' \delta^{d - (d+1)/2}$. Calling a subset $K \subset \mathbb{R}^d$ a Kakeya (Besicovitch) set when for every unit vector $\omega \in \mathbb{S}^{d-1}$ there exists $x \in \mathbb{R}^d$ with $\{x + t\omega : -1/2 \le t \le 1/2\} \subseteq K$, dyadic pigeonholing over tube scales deduces

$$\dim_H(K) \ge \frac{d+1}{2}.$$

The proof balances the average multiplicity $M = |\mathcal{T}| \delta^{d-1} / |\bigcup_T T|$ against a single bush: choosing a point $x$ contained in at least $M$ tubes of $\mathcal{T}$, the $\delta$-separated tubes through $x$ have bounded overlap outside the ball $B(x, 1/2)$, forcing $|\bigcup_T T| \gtrsim_d M \delta^{d-1}$. Bourgain improved $(d+1)/2$ strictly for $d \ge 3$ by combining multiple bushes, and Wolff later proved $\dim_H(K) \ge (d+2)/2$ via the hairbrush method.

## Depends on

- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Remarks

This bush estimate is an elementary method bound; related Euclidean Kakeya bounds and conjectures in the graph include [Logarithmic lower bound for the union of separated unit tubes](../fourier-transform/kakeya-sets/logarithmic-volume-bound-for-separated-tubes.md), [Kakeya conjecture: full Hausdorff dimension in every dimension?](../fourier-transform/kakeya-sets/full-hausdorff-dimension-every-euclidean-kakeya-set.md), and [Wang–Zahl theorem: the Kakeya conjecture in three dimensions](../fourier-transform/kakeya-sets/wang-zahl-kakeya-dim-h.md). As a related Fourier-analytic consequence of Besicovitch sets, see [Fefferman's ball multiplier theorem](../fourier-transform/kakeya-sets/not-exists-e-lp-norm-ball-multiplier-le.md).

## Sources

- J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*, Geom. Funct. Anal. 1(2) (1991), 147–187, [DOI: 10.1007/bf01896376](https://doi.org/10.1007/bf01896376).
- T. Wolff, *An improved bound for Kakeya type maximal functions*, Rev. Mat. Iberoam. 11(3) (1995), 651–674, [DOI: 10.4171/rmi/188](https://doi.org/10.4171/rmi/188).
