# Ray–Singer analytic torsion

For a closed oriented Riemannian manifold $(M, g)$ equipped with a flat unitary vector bundle $E_\rho$, the Ray–Singer analytic torsion $T_{\mathrm{RS}}(M, E_\rho) > 0$ is defined from the zeta-regularized determinants of the Hodge Laplacians $\Delta_{q,\rho}$ on $E_\rho$-valued $q$-forms.

Let $(M, g)$ be a closed oriented smooth Riemannian manifold of dimension $n \ge 1$, and let $\rho : \pi_1(M) \to U(r)$ be a unitary (or orthogonal) representation defining a flat Hermitian vector bundle $E_\rho \to M$ with flat exterior derivative $d_\rho$ and formal $L^2$-adjoint $d_\rho^*$. For each $0 \le q \le n$, let $\Delta_{q,\rho} = d_\rho d_\rho^* + d_\rho^* d_\rho$ be the nonnegative Hodge Laplacian acting on smooth $E_\rho$-valued $q$-forms $\Omega^q(M; E_\rho)$, with positive discrete eigenvalues $0 < \lambda_{q,1} \le \lambda_{q,2} \le \cdots$ (counted with multiplicity, omitting $\ker \Delta_{q,\rho}$). Define the spectral zeta function

$$
\zeta_{\Delta_{q,\rho}}(s) := \sum_{j \ge 1} \lambda_{q,j}^{-s} \qquad \left(\operatorname{Re} s > \frac{n}{2}\right),
$$

which continues meromorphically to $\mathbb{C}$ and is regular at $s = 0$. The **Ray–Singer analytic torsion** $T_{\mathrm{RS}}(M, E_\rho) > 0$ is defined by

$$
\log T_{\mathrm{RS}}(M, E_\rho) := \frac{1}{2} \sum_{q=0}^{n} (-1)^q\,q\,\zeta_{\Delta_{q,\rho}}'(0) = -\frac{1}{2} \sum_{q=0}^{n} (-1)^q\,q\,\log \det{}'(\Delta_{q,\rho}),
$$

where $\det{}'(\Delta_{q,\rho}) := \exp(-\zeta_{\Delta_{q,\rho}}'(0))$.

## Remarks

- In any even dimension $n = 2m$, Poincaré duality $\Delta_{q,\rho} \cong \Delta_{n-q,\rho}$ together with the Hodge-decomposition cancellation $\sum_{q=0}^n (-1)^q \zeta_{\Delta_{q,\rho}}(s) \equiv 0$ yields $\log T_{\mathrm{RS}}(M, E_\rho) = 0$, hence $T_{\mathrm{RS}}(M, E_\rho) = 1$ (Ray–Singer 1971, Theorem 2.3).
- When $E_\rho$ is acyclic ($H^q(M; E_\rho) = 0$ for all $q$), Ray and Singer (1971, Theorem 2.1) proved that $T_{\mathrm{RS}}(M, E_\rho)$ is independent of the Riemannian metric $g$, and Cheeger (1979) and Müller (1978) proved that it equals the combinatorial Reidemeister torsion $\tau(M, E_\rho)$.

## Depends on

- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Analytic torsion and Quillen metrics](../../../../AlgebraicGeometry/arakelov-geometry/characteristic-classes-and-riemann-roch/analytic-torsion-and-quillen-metrics.md)

## Proof depends on

None.

## Sources

- D. B. Ray and I. M. Singer, *R-torsion and the Laplacian on Riemannian manifolds*, Adv. Math. 7 (1971), no. 2, 145–210, Definition 1.6 and Theorem 2.3, [DOI: 10.1016/0001-8708(71)90045-4](https://doi.org/10.1016/0001-8708(71)90045-4).
- J. Cheeger, *Analytic torsion and the heat equation*, Ann. of Math. (2) 109 (1979), no. 2, 259–322, [DOI: 10.2307/1971113](https://doi.org/10.2307/1971113).
- W. Müller, *Analytic torsion and R-torsion of Riemannian manifolds*, Adv. Math. 28 (1978), no. 3, 233–305, [DOI: 10.1016/0001-8708(78)90116-0](https://doi.org/10.1016/0001-8708(78)90116-0).
