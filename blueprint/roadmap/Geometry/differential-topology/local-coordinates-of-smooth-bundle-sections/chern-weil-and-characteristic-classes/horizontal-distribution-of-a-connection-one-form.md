# Horizontal distribution of a connection one-form

This page is about the tangent subspaces of a principal $G$-bundle on which a connection one-form vanishes. It asks how these subspaces sit relative to the vertical directions and to the right action of $G$.

Let $G$ be a Lie group with Lie algebra $\mathfrak{g}$, and let $M$ be a smooth manifold without boundary. Let $\pi : P \to M$ be a [principal $G$-bundle](principal-g-bundle.md) with right action $R_g(p) = p \cdot g$. Let $\omega \in \Omega^1(P; \mathfrak{g})$ be a [connection one-form](connection-one-form-on-a-principal-g-bundle.md) on $P$. For $p \in P$, $d\pi_p : T_p P \to T_{\pi(p)} M$ is the differential of $\pi$, and $\ker(d\pi)$ is the vertical distribution $p \mapsto \ker(d\pi_p)$. A distribution $H$ on $P$ assigns a linear subspace $H_p \subset T_p P$ to each $p \in P$. It is $G$-invariant if $dR_g(H_p) = H_{p \cdot g}$ for all $p \in P$ and $g \in G$. It is complementary to $\ker(d\pi)$ if $T_p P = H_p \oplus \ker(d\pi_p)$ for every $p \in P$. A distribution with these two properties is called horizontal.

**Proposition.** Let $\omega$ be a connection one-form on $P$. The kernel $H_p = \ker(\omega_p) \subset T_p P$ defines a $G$-invariant horizontal distribution complementary to $\ker(d\pi)$.

## Depends on

- [Principal G-bundle](principal-g-bundle.md)
- [Connection one-form on a principal G-bundle](connection-one-form-on-a-principal-g-bundle.md)

## Proof depends on

- [Lie group](../../lie-group.md)
- [Connection one-form on a principal G-bundle](connection-one-form-on-a-principal-g-bundle.md)

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Ch. II, §1, Proposition 1.1.
- L. W. Tu, [*Differential Geometry: Connections, Curvature, and Characteristic Classes*](https://doi.org/10.1007/978-3-319-55084-8), Springer GTM 275, 2017, Ch. 6, §28.
