# Strichartz estimates for Schrödinger, wave, and Airy equations

Combining dispersive decay with the Keel–Tao framework yields homogeneous and inhomogeneous Strichartz estimates for the Euclidean Schrödinger group and homogeneous estimates for the wave group.

For initial data $u_0 \in \mathcal{S}(\mathbb{R}^d)$ and forcing $F \in \mathcal{S}(\mathbb{R} \times \mathbb{R}^d)$, these linear dispersive groups satisfy the following mixed-norm space-time estimates:

1. **Schrödinger ($d \ge 1$):** For all sharp $d/2$-admissible pairs $(q, r)$ and $(\tilde{q}, \tilde{r})$,

$$\|e^{it\Delta} u_0\|_{L^q_t(\mathbb{R}; L^r_x(\mathbb{R}^d))} \lesssim_{d,q,r} \|u_0\|_{L^2(\mathbb{R}^d)},$$

$$\left\| \int_0^t e^{i(t-s)\Delta} F(s)\,ds \right\|_{L^q_t L^r_x} \lesssim_{d,q,r,\tilde{q},\tilde{r}} \|F\|_{L^{\tilde{q}'}_t L^{\tilde{r}'}_x}.$$

2. **Wave ($d \ge 2$):** For every $(d-1)/2$-admissible pair $(q, r)$ with $r < \infty$ and regularity $s = d(1/2 - 1/r) - 1/q$,

$$\|e^{it\sqrt{-\Delta}} u_0\|_{L^q_t(\mathbb{R}; L^r_x(\mathbb{R}^d))} \lesssim_{d,q,r} \|u_0\|_{\dot{H}^s(\mathbb{R}^d)}.$$

(The restriction $r < \infty$ excludes $(q, r, d) = (4, \infty, 2)$, where Littlewood–Paley summation in $L^r_x$ fails without Besov replacement.)

In the diagonal Schrödinger case $q = r = 2(d+2)/d$, the homogeneous estimate is equivalent via spacetime Fourier transform to the Tomas–Stein restriction theorem for the paraboloid $\mathbb{P}^d \subset \mathbb{R}^{d+1}$.

## Depends on

- [Strichartz admissible exponent pair](strichartz-admissible-pair.md)
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](free-schrodinger-propagator-dispersive-decay.md)
- [Dispersive decay for the wave and Airy propagators](wave-and-airy-dispersive-decay.md)

## Proof depends on

- [Strichartz admissible exponent pair](strichartz-admissible-pair.md)
- [Keel–Tao abstract Strichartz estimate](keel-tao-abstract-strichartz-estimate.md)
- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](free-schrodinger-propagator-dispersive-decay.md)
- [Dispersive decay for the wave and Airy propagators](wave-and-airy-dispersive-decay.md)
- [Tomas–Stein Fourier restriction theorem](../oscillatory-integrals-and-restriction/tomas-stein-fourier-restriction.md)
- [Littlewood–Paley square function equivalence in $L^p$](../oscillatory-integrals-and-restriction/littlewood-paley-square-function-equivalence.md)
- [Sharp Kato smoothing identity for Schwartz data](../../partial-differential-equations/airy-equation-and-kato-smoothing/integral-norm-deriv-airy-solution-sq-eq.md)

## Expansion

Derived here, not stated in the sources: for the Airy group ($d = 1$), the [Keel–Tao estimate](keel-tao-abstract-strichartz-estimate.md) with $\sigma = 1/3$ and the Airy dispersive bound give, for every sharp $1/3$-admissible pair $(q, r)$ (for example $(q, r) = (8, 8)$),

$$\|e^{-t\partial_x^3} u_0\|_{L^q_t(\mathbb{R}; L^r_x(\mathbb{R}))} \lesssim_{q,r} \|u_0\|_{L^2(\mathbb{R})}.$$

## Sources

- R. S. Strichartz, *Restrictions of Fourier transforms to quadratic surfaces and decay of solutions of wave equations*, Duke Math. J. 44(3) (1977), 705–714, [DOI: 10.1215/s0012-7094-77-04430-1](https://doi.org/10.1215/s0012-7094-77-04430-1).
- J. Ginibre and G. Velo, *The global Cauchy problem for the non linear Klein-Gordon equation*, Math. Z. 189(4) (1985), 487–505, [DOI: 10.1007/bf01168155](https://doi.org/10.1007/bf01168155).
- M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120(5) (1998), 955–980, Corollaries 1.3 and 1.4, [DOI: 10.1353/ajm.1998.0039](https://doi.org/10.1353/ajm.1998.0039).
