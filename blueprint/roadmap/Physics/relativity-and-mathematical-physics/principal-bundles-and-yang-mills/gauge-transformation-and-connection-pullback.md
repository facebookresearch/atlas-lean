# Gauge transformations and connection transformation law

Vertical $G$-equivariant bundle automorphisms form the gauge group $\mathcal{G}(P)$, acting affinely on connections by $A' = g^{-1} A g + g^{-1} dg$ and homogeneously on curvature by $F' = g^{-1} F g$.

Let $\pi : P \to M$ be a smooth principal $G$-bundle. A **gauge transformation** of $P$ is a smooth diffeomorphism $f : P \to P$ covering the identity on $M$ ($\pi \circ f = \pi$) and commuting with the right $G$-action ($f(pg) = f(p)g$ for all $p \in P$, $g \in G$). Under composition, these automorphisms form the gauge group $\mathcal{G}(P)$.

Because $G$ acts freely and transitively on fibers, every $f \in \mathcal{G}(P)$ corresponds bijectively to a smooth equivariant map $\sigma : P \to G$ satisfying $\sigma(pg) = g^{-1} \sigma(p) g$ via $f(p) = p\,\sigma(p)$. Let $\theta_G \in \Omega^1(G; \mathfrak{g})$ denote the left-invariant Maurer–Cartan $1$-form of $G$ ($(\theta_G)_g(v) = (L_{g^{-1}})_* v$).

**Theorem (Gauge transformation law).** For any smooth connection $\omega \in \mathcal{A}(P)$ with curvature $\Omega$ and any gauge transformation $f \in \mathcal{G}(P)$ with associated equivariant map $\sigma : P \to G$:

1. The pullback $f^* \omega$ is again a smooth connection on $P$ given by

$$
f^* \omega = \operatorname{Ad}_{\sigma^{-1}} \circ \omega + \sigma^* \theta_G.
$$

2. The curvature of $f^* \omega$ is the pullback $f^* \Omega$, which transforms homogeneously in the adjoint representation:

$$
f^* \Omega = \operatorname{Ad}_{\sigma^{-1}} \circ \Omega.
$$

In a local section $s : U \to P$ with matrix Lie group $G \subseteq \mathrm{GL}(N, \mathbb{C})$, writing $g = \sigma \circ s : U \to G$, $A = s^* \omega$, and $F_A = s^* \Omega$, the pulled-back potential $A' = s^*(f^* \omega)$ and field strength $F_{A'} = s^*(f^* \Omega)$ satisfy

$$
A' = g^{-1} A g + g^{-1} dg, \qquad F_{A'} = g^{-1} F_A g.
$$

Infinitesimally, for a one-parameter family $\sigma_t = \exp(t \xi)$ with $\xi \in \Omega^0(M; \operatorname{ad} P)$,

$$
\left.\frac{d}{dt}\right|_{t=0} (f_t^* \omega) = d\xi + [\omega, \xi] = d_A \xi.
$$

## Depends on

- [Principal bundles and Ehresmann connections](principal-bundle-and-ehresmann-connection.md)
- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)

## Proof depends on

- [Principal bundles and Ehresmann connections](principal-bundle-and-ehresmann-connection.md)
- [Curvature two-form and Cartan's second structure equation](curvature-two-form-and-structure-equation.md)

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 5, §5.3, Definition 5.3.1 and Proposition 5.3.3 (gauge transformations), and §5.4, Theorem 5.4.4 (the transformation law of the connection form).
- S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press, 1990. https://doi.org/10.1093/oso/9780198535539.001.0001, Chapter 2, §2.1.1 (gauge group action on the affine space of connections).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapter 3 (gauge transformations of connections and curvature).
