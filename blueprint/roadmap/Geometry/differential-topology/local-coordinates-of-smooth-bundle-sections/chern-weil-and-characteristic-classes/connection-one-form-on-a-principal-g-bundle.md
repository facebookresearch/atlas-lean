# Connection one-form on a principal G-bundle

This page defines a connection one-form on a principal $G$-bundle. This is a Lie-algebra-valued one-form on the total space that is fixed on vertical vectors and is compatible with the right action of $G$.

Let $G$ be a Lie group with Lie algebra $\mathfrak{g}$, and let $M$ be a smooth manifold without boundary. Let $\pi : P \to M$ be a [principal $G$-bundle](principal-g-bundle.md) with right action $(p, g) \mapsto R_g(p) = p \cdot g$. The map $\exp : \mathfrak{g} \to G$ is the exponential map of $G$. The space $\Omega^1(P; \mathfrak{g})$ is the space of smooth $1$-forms on $P$ with values in the vector space $\mathfrak{g}$. For $g \in G$, $\operatorname{Ad}(g) : \mathfrak{g} \to \mathfrak{g}$ is the differential at the identity of the conjugation $h \mapsto g h g^{-1}$. The pullback $(R_g)^* \omega$ is the form with $((R_g)^* \omega)_p(v) = \omega_{p \cdot g}(dR_g(v))$ for $v \in T_p P$.

**Definition.** For $X \in \mathfrak{g}$, let $X^\sharp_p = \left.\frac{d}{dt}\right|_{t=0}(p \cdot \exp(tX))$ be the fundamental vertical vector field. A **connection one-form** on $P$ is a smooth $\mathfrak{g}$-valued $1$-form $\omega \in \Omega^1(P; \mathfrak{g})$ satisfying $\omega(X^\sharp) = X$ for all $X \in \mathfrak{g}$ and $(R_g)^* \omega = \operatorname{Ad}(g^{-1}) \omega$ for all $g \in G$.

## Depends on

- [Lie group](../../lie-group.md)
- [Principal G-bundle](principal-g-bundle.md)

## Proof depends on

None.

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Ch. II, §1.
- L. W. Tu, [*Differential Geometry: Connections, Curvature, and Characteristic Classes*](https://doi.org/10.1007/978-3-319-55084-8), Springer GTM 275, 2017, Ch. 6, §28.
