# Bourgain bush argument and Kakeya dimension lower bound

Bourgain's geometric bush argument bounds the volume of any union of direction-separated $\delta$-tubes in $\mathbb{R}^d$ ($d \ge 2$) from below, implying Hausdorff dimension at least $(d+1)/2$ for every $d$-dimensional Euclidean Kakeya set.

Let $d \ge 2$ and $\delta \in (0, 1/2]$. Suppose $\mathcal{T}$ is a finite collection of cylindrical tubes $T \subset \mathbb{R}^d$ of cross-sectional radius $\delta$ and length $1$ whose unit direction vectors $\omega_T \in \mathbb{S}^{d-1}$ are $\delta$-separated, meaning $|\omega_T - \omega_{T'}| \ge \delta$ for distinct $T, T' \in \mathcal{T}$.

Then there exists a constant $c_d > 0$ depending only on $d$ such that the $d$-dimensional Lebesgue measure of the union satisfies

$$\left| \bigcup_{T \in \mathcal{T}} T \right| \ge c_d |\mathcal{T}|^{1/2} \delta^{d-1}.$$

Call a subset $K \subset \mathbb{R}^d$ a Kakeya (Besicovitch) set when for every unit vector $\omega \in \mathbb{S}^{d-1}$ there exists $x \in \mathbb{R}^d$ with $\{x + t\omega : -1/2 \le t \le 1/2\} \subseteq K$. Then every Kakeya set $K \subset \mathbb{R}^d$ satisfies

$$\dim_H(K) \ge \frac{d+1}{2}.$$

## Depends on

- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Sources

- J. Bourgain, *Besicovitch type maximal operators and applications to Fourier analysis*, Geom. Funct. Anal. 1(2) (1991), 147–187, [DOI: 10.1007/bf01896376](https://doi.org/10.1007/bf01896376).
- T. Wolff, *An improved bound for Kakeya type maximal functions*, Rev. Mat. Iberoam. 11(3) (1995), 651–674, [DOI: 10.4171/rmi/188](https://doi.org/10.4171/rmi/188).
