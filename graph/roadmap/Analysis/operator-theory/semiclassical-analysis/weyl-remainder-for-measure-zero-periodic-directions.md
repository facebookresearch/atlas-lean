# Duistermaat–Guillemin refinement of Weyl's law under non-periodicity

On a compact smooth $n$-dimensional Riemannian manifold $(M, g)$ without boundary ($n \ge 2$) whose periodic unit-speed geodesics form a set of Liouville measure zero in $S^*M$, the Duistermaat–Guillemin theorem sharpens Hörmander's $O(\lambda^{(n-1)/2})$ Weyl remainder to $o(\lambda^{(n-1)/2})$.

**Theorem (Duistermaat–Guillemin).** Let $(M, g)$ be a closed smooth Riemannian manifold of dimension $n \ge 2$. Assume that the set of points $(x, \xi) \in S^*M$ lying on a periodic geodesic has Liouville measure zero. List the eigenvalues $E_j$ of $-\Delta_g$ in nondecreasing order with multiplicity, including zero. Let $N(\lambda)=\#\{j\ge 0:E_j\le\lambda\}$ and let $\omega_n$ be the Lebesgue volume of the open unit ball in $\mathbb R^n$. Then

$$
N(\lambda) = \frac{\omega_n \operatorname{Vol}_g(M)}{(2\pi)^n} \lambda^{n/2} + o\!\left(\lambda^{(n-1)/2}\right) \qquad \text{as } \lambda \to +\infty.
$$

More generally, for any positive self-adjoint elliptic $P \in \Psi^1_{\mathrm{cl}}(M)$ with vanishing subprincipal symbol whose periodic bicharacteristics of $p_1 = \sigma_1(P)$ have Liouville measure zero in $S^*M$, let $\mu_j$ list the eigenvalues of $P$ in nondecreasing order with multiplicity. Then $N_P(\lambda) = \#\{j\ge 0 : \mu_j \le \lambda\}$ satisfies

$$
N_P(\lambda) = (2\pi)^{-n} \operatorname{Vol}_{T^*M}(\{p_1 \le 1\}) \lambda^n + o(\lambda^{n-1}) \qquad \text{as } \lambda \to +\infty.
$$

## Expansion

A good expansion contains:

1. **Half-wave propagator as a global FIO:** construction of $U(t) = e^{-it\sqrt{-\Delta_g}}$ in $I^{-1/4}(\mathbb{R} \times M, M; C_{\mathrm{geo}})$ for all $t \in \mathbb{R}$.
2. **Wave trace near zero:** compute the leading singularity at $t=0$ and the vanishing of the subleading coefficient for zero subprincipal symbol. For the Laplacian, relate the positive-time Poisson relation to the sign convention for $U(t)$. Establish the corresponding propagation and trace statements for the general first-order operator.
3. **Long-time Tauberian estimate:** for each large time cutoff, localize near and away from returning directions. Use the measure-zero hypothesis to control the part near returns, then justify passage from smoothed counts to the little-o remainder as the cutoff grows. Containment of singular support alone gives no bound at a return time.

## Depends on

- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md): use the enumeration $E_j=\lambda_j$ of the eigenvalues of $-\Delta_g$ with multiplicity.
- [Nonnegative discrete spectrum](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/nonnegative-discrete-spectrum.md)
- [Volume of the unit ball](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/unit-ball-volume.md)
- [Riemannian volume](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Geodesic flow on the unit tangent bundle](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/is-unit-geodesic-flow.md): use the metric to identify unit tangent and unit cotangent vectors.
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md): for the Hamiltonian trajectories of the principal symbol.
- [Classical (polyhomogeneous) symbols](../pseudodifferential-calculus/polyhomogeneous-classical-symbols.md)
- [Coordinate invariance and pseudodifferential operators on manifolds](../elliptic-pseudodifferential-operators/pseudodifferential-operators-on-manifolds.md)
- [Characteristic set and elliptic pseudodifferential symbols](../elliptic-pseudodifferential-operators/characteristic-set-and-elliptic-symbols.md)
- [Eventual bounds at every positive scale](../../asymptotic-analysis/little-o-along-a-filter/eventual-bounds-at-every-positive-scale.md)

## Proof depends on

- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md)
- [Global principal symbol calculus, Maslov bundle, and clean FIO composition](../fourier-integral-operators/global-fio-principal-symbol-and-maslov-bundle.md)
- [Semiclassical Egorov theorem](semiclassical-egorov-theorem.md)
- [Period obstruction to a positive-time trace singularity](period-obstruction-to-a-positive-time-trace-singularity.md): locate possible nonzero singular times for the Laplacian, without estimating their size.

## Sources

- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, arXiv:1504.02000v1][zelditch2015inverseV1], 8 April 2015, §§1.1–1.3, (3)–(6), pp. 5–6, for the half-wave trace and Poisson relation only.
- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, *Notices of the ICCM* 2(2) (2014), 1–20][zelditch2014inverse] (not read; unverified).
- Johannes J. Duistermaat and Victor W. Guillemin, "The spectrum of positive elliptic operators and periodic bicharacteristics", *Inventiones Mathematicae* **29** (1975), 39–79, Theorem 3.5 and Corollary 3.6, [DOI: 10.1007/bf01405172](https://doi.org/10.1007/bf01405172) (not read; unverified).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Section 29.3, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9) (not read; unverified).

[zelditch2015inverseV1]: https://arxiv.org/abs/1504.02000v1
[zelditch2014inverse]: https://intlpress.com/site/pub/files/_fulltext/journals/iccm/2014/0002/0002/ICCM-2014-0002-0002-a001.pdf
