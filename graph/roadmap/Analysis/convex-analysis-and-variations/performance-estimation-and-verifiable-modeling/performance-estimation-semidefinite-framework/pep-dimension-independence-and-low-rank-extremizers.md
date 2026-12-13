# Dimension independence and Barvinok–Pataki low-rank PEP extremizers

The exact worst-case PEP value $w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d)$ is independent of the ambient dimension once $d \ge N + 2$, and whenever the PEP SDP attains its optimum at an extreme point with $k$ active scalar constraints, there exists an extremal function supported in dimension $r$ with $r(r + 1)/2 \le k$.

Let $0 \le \mu < L < \infty$, let $N \ge 1$, let $D > 0$, and consider an $N$-step FSLFOM $\mathcal{M}$ whose primal PEP SDP (P-PEP) is feasible and attains a finite optimal value.

First, **large-scale dimension independence** holds: for every $d_1, d_2 \ge N + 2$, $w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d_1) = w(\mathcal{M}, \mathcal{F}_{\mu, L}, N, D, d_2) = \operatorname{val}(\text{P-PEP})$.

Second, by the **Barvinok–Pataki rank bound** for extreme points of spectrahedra, if $(G^\star, F^\star)$ is an extreme point of the optimal set of (P-PEP) and $k$ is the number of linear scalar constraints active at $(G^\star, F^\star)$, then the rank $r := \operatorname{rank}(G^\star)$ satisfies

$$
\frac{r(r + 1)}{2} \le k,
$$

and consequently there exists a worst-case extremal function $f^\star \in \mathcal{F}_{\mu, L}(\mathbb{R}^r)$ attaining the full large-scale worst-case value already in dimension $r$.

In benchmark instances such as fixed-step gradient descent on $\mathcal{F}_{0, L}$ with $0 < h \le 1/L$ (Drori–Teboulle 2014) and OGM on $\mathcal{F}_{0, L}$ (Kim–Fessler 2016), an optimal Gram matrix of rank $r = 1$ exists, explaining why one-dimensional Huber functions attain the exact large-scale worst-case bound.

## Depends on

- [Exactness of the PEP SDP without dimension relaxation](exactness-without-dimension-relaxation.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)

## Proof depends on

- [Exactness of the PEP SDP without dimension relaxation](exactness-without-dimension-relaxation.md)
- [Rank-constrained Gram-matrix realization](rank-constrained-gram-matrix-realization.md)

## Sources

- A. I. Barvinok, "Problems of distance geometry and convex properties of quadratic maps," *Discrete & Computational Geometry* 13(2):189–202, 1995, Theorem 2.2, [doi:10.1007/BF02574037](https://doi.org/10.1007/BF02574037).
- G. Pataki, "On the rank of extreme matrices in semidefinite programs and the multiplicity of optimal eigenvalues," *Mathematics of Operations Research* 23(2):339–358, 1998, Theorem 2.1, [doi:10.1287/moor.23.2.339](https://doi.org/10.1287/moor.23.2.339).
- Y. Drori and M. Teboulle, "Performance of first-order methods for smooth convex minimization: a novel approach," *Mathematical Programming* 145(1–2):451–482, 2014, Section 3.2, [doi:10.1007/s10107-013-0653-0](https://doi.org/10.1007/s10107-013-0653-0).
- D. Kim and J. A. Fessler, "Optimized first-order methods for smooth convex minimization," *Mathematical Programming* 159(1–2):81–107, 2016, Theorem 3, [doi:10.1007/s10107-015-0949-3](https://doi.org/10.1007/s10107-015-0949-3).
