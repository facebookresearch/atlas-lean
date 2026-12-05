# Bourgain's $n^{1/4} \log n$ bound on the isotropic constant

Bourgain broke the classical $O(n^{1/2})$ John-ellipsoid barrier for the slicing problem, proving that every convex body $K \subset \mathbb{R}^n$ ($n \ge 2$) satisfies $L_K \le C n^{1/4} \log n$.

There exists an absolute constant $C > 0$ such that for every integer $n \ge 2$ and every convex body $K \subset \mathbb{R}^n$,

$$L_K \le C n^{1/4} \log n.$$

Equivalently, by the Milman–Pajor equivalence, every convex body $K \subset \mathbb{R}^n$ ($n \ge 2$) of volume $1$ admits a hyperplane $H$ through its barycenter with

$$\mathrm{vol}_{n-1}(K \cap H) \ge \frac{c}{n^{1/4} \log n}$$

for an absolute constant $c > 0$. Bourgain's proof combines the Brunn–Minkowski inequality, covering-number (entropy) estimates for sections of $K$ in the Euclidean metric, and a maximal-type Gaussian comparison to bound the volume ratio against a Euclidean ball of radius $\sqrt{n} L_K$.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../is-convex-body.md)
- [Isotropic constant of a convex body](../../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)

## Proof depends on

- [Isotropic position of a convex body](isotropic-position-convex-body.md)
- [Milman–Pajor equivalence between hyperplane slicing and the isotropic constant](milman-pajor-slicing-isotropic-equivalence.md)
- [Isotropic constant of a convex body](../../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/body-isotropic-constant.md)

## Sources

- J. Bourgain, *On the distribution of polynomials on high dimensional convex sets*, in *Geometric Aspects of Functional Analysis*, Lecture Notes in Mathematics 1469, Springer (1991), 127–137, [DOI: 10.1007/bfb0089219](https://doi.org/10.1007/bfb0089219).
- S. Brazitikos, A. Giannopoulos, P. Valettas, and B.-H. Vritsiou, *Geometry of Isotropic Convex Bodies*, AMS Mathematical Surveys and Monographs 196 (2014), Ch. 3, [DOI: 10.1090/surv/196](https://doi.org/10.1090/surv/196).
