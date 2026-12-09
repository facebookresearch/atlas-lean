# Yang–Mills action functional

The Yang–Mills functional integrates the squared norm of the curvature $2$-form $F_A$ against an $\operatorname{Ad}$-invariant pairing on $\mathfrak{g}$ and the metric volume form, yielding a gauge-invariant action on connections.

Let $(M, g)$ be an oriented smooth $n$-dimensional pseudo-Riemannian manifold ($n \ge 2$) with volume form $\mathrm{vol}_g$ and Hodge star operator $\star : \Omega^k(M) \to \Omega^{n-k}(M)$, extended fiberwise to $\operatorname{ad} P$-valued forms. Let $\pi : P \to M$ be a smooth principal $G$-bundle, and fix a nondegenerate $\operatorname{Ad}$-invariant symmetric bilinear form $\langle \cdot, \cdot \rangle_{\mathfrak{g}}$ on $\mathfrak{g}$ (for a compact Lie group $G$ embedded in $\mathrm{U}(N)$, one takes the positive-definite pairing $\langle X, Y \rangle_{\mathfrak{g}} = -\operatorname{tr}(XY)$).

Because $\langle \cdot, \cdot \rangle_{\mathfrak{g}}$ is $\operatorname{Ad}$-invariant, it descends to a smooth symmetric bilinear fiber metric on $\operatorname{ad} P = P \times_{\operatorname{Ad}} \mathfrak{g}$. Combined with the pointwise inner product on $\Lambda^2 T^* M$ induced by $g$, the pointwise density satisfies

$$
\langle F_A, F_A \rangle_{\mathfrak{g}, g}\,\mathrm{vol}_g = \langle F_A \wedge \star F_A \rangle_{\mathfrak{g}},
$$

where $\langle \alpha \wedge \beta \rangle_{\mathfrak{g}}$ combines the wedge product of scalar forms with the pairing on $\operatorname{ad} P$.

For any relatively compact open subset $U \Subset M$ (or for $U = M$ whenever $M$ is closed or $F_A$ is square-integrable), the **Yang–Mills action functional** on smooth connections $A \in \mathcal{A}(P)$ is

$$
\mathcal{YM}_U(A) = \frac{1}{2} \int_U \langle F_A \wedge \star F_A \rangle_{\mathfrak{g}} = \frac{1}{2} \int_U \langle F_A, F_A \rangle_{\mathfrak{g}, g}\,\mathrm{vol}_g.
$$

In local coordinates with $F_A = \frac{1}{2} F_{\mu\nu}\,dx^\mu \wedge dx^\nu$, the pointwise norm and action take the standard coordinate form

$$
\langle F_A, F_A \rangle_{\mathfrak{g}, g} = \frac{1}{2} g^{\mu\alpha} g^{\nu\beta} \langle F_{\mu\nu}, F_{\alpha\beta} \rangle_{\mathfrak{g}}, \qquad \mathcal{YM}_U(A) = \frac{1}{4} \int_U \langle F_{\mu\nu}, F^{\mu\nu} \rangle_{\mathfrak{g}}\,\mathrm{vol}_g.
$$

By $\operatorname{Ad}$-invariance of $\langle \cdot, \cdot \rangle_{\mathfrak{g}}$ and homogeneous transformation of $F_A$, $\mathcal{YM}_U(f^* A) = \mathcal{YM}_U(A)$ for every gauge transformation $f \in \mathcal{G}(P)$.

## Depends on

- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)
- [Gauge transformations and connection transformation law](gauge-transformation-and-connection-pullback.md)
- [Associated vector bundles and covariant exterior derivative](associated-vector-bundle-and-covariant-derivative.md)

## Proof depends on

- [Gauge transformations and connection transformation law](gauge-transformation-and-connection-pullback.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 7, §7.3, Theorem 7.3.2 (the Yang–Mills Lagrangian and gauge invariance).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapter 4 (Yang–Mills action functional on pseudo-Riemannian manifolds).
- S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press, 1990. https://doi.org/10.1093/oso/9780198535539.001.0001, Chapter 2, §2.1.4 (the Yang–Mills functional in four-dimensional Riemannian geometry).
