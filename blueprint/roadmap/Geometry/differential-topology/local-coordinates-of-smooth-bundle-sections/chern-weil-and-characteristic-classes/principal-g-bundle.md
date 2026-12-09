# Principal G-bundle

This page defines a principal $G$-bundle over a smooth manifold. This is a fiber bundle on which a Lie group acts on the right along the fibers, and which looks like a product with the group near each point of the base.

Let $G$ be a Lie group with identity element $e$, and let $M$ be a smooth manifold without boundary. A smooth right action of $G$ on a manifold $P$ is a smooth map $P \times G \to P$, $(p, g) \mapsto R_g(p) = p \cdot g$, with $p \cdot e = p$ and $(p \cdot g) \cdot h = p \cdot (gh)$. The fiber over $x \in M$ is $\pi^{-1}(x) = \{p \in P : \pi(p) = x\}$. The action is free if $p \cdot g = p$ holds only for $g = e$. It is transitive on a fiber if any two points of that fiber are related by some $g \in G$. A map $\psi : \pi^{-1}(U) \to U \times G$ is over $U$ if its first component is $\pi$. It is $G$-equivariant if $\psi(p \cdot g) = (x, hg)$ whenever $\psi(p) = (x, h)$, so $G$ acts on $U \times G$ by right multiplication on the second factor.

**Definition.** A smooth surjection $\pi : P \to M$ with a smooth right action $P \times G \to P$, $(p, g) \mapsto R_g(p) = p \cdot g$, is a **principal $G$-bundle** if $G$ acts freely and transitively on each fiber $\pi^{-1}(x)$ and every $x \in M$ has an open neighborhood $U$ with a $G$-equivariant diffeomorphism $\psi : \pi^{-1}(U) \xrightarrow{\sim} U \times G$ over $U$.

## Depends on

- [Lie group](../../lie-group.md)

## Proof depends on

None.

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963, Ch. I, §5.
- L. W. Tu, [*Differential Geometry: Connections, Curvature, and Characteristic Classes*](https://doi.org/10.1007/978-3-319-55084-8), Springer GTM 275, 2017, Ch. 6, §27.
