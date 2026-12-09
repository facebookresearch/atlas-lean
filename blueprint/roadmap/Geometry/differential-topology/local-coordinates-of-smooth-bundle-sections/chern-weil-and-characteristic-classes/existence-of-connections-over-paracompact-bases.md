# Existence of connections over paracompact bases

This page asks whether a principal $G$-bundle always carries a connection one-form. It answers the question for bundles whose base manifold is paracompact.

Let $G$ be a Lie group with Lie algebra $\mathfrak{g}$, and let $M$ be a smooth manifold without boundary. The manifold $M$ is paracompact if every open cover of $M$ has a locally finite open refinement. Let $\pi : P \to M$ be a [principal $G$-bundle](principal-g-bundle.md). A connection on $P$ is a [connection one-form](connection-one-form-on-a-principal-g-bundle.md) $\omega \in \Omega^1(P; \mathfrak{g})$. This is a smooth $\mathfrak{g}$-valued $1$-form on $P$ that satisfies $\omega(X^\sharp) = X$ for all $X \in \mathfrak{g}$, and $(R_g)^* \omega = \operatorname{Ad}(g^{-1}) \omega$ for all $g \in G$. Here $X^\sharp_p = \left.\frac{d}{dt}\right|_{t=0}(p \cdot \exp(tX))$ is the fundamental vertical vector field and $R_g(p) = p \cdot g$ is the right action.

**Theorem.** Every principal $G$-bundle over a paracompact smooth manifold admits a connection via partitions of unity.

## Depends on

- [Principal G-bundle](principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](connection-one-form-on-a-principal-g-bundle.md)

## Proof depends on

- [Lie group](../../lie-group.md)
- [Existence of smooth partitions of unity](../../partition-of-unity-existence.md)
- [Principal G-bundle](principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](connection-one-form-on-a-principal-g-bundle.md)

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Ch. II, §2, Theorem 2.1.
- L. W. Tu, [*Differential Geometry: Connections, Curvature, and Characteristic Classes*](https://doi.org/10.1007/978-3-319-55084-8), Springer GTM 275, 2017, Ch. 6, §28.
