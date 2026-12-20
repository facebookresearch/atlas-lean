# The complex logarithm on the universal cover of the punctured plane

Penrose (§5.3 and §8.1 (not read; unverified)) states that $\exp:\mathbb{C}\to\mathbb{C}^\times=\mathbb{C}\setminus\{0\}$ is a holomorphic universal covering map whose deck transformations are $w\mapsto w+2\pi ik$, $k\in\mathbb{Z}$. On the covering space the identity map is a single-valued inverse of $\exp$, and the multivaluedness of $\log z$ is the monodromy of this covering.

Precisely:

1. $\exp$ is holomorphic and surjective onto $\mathbb{C}^\times$, and every $z_0\in\mathbb{C}^\times$ has an open disc $D\subseteq\mathbb{C}^\times$ around it such that $\exp^{-1}(D)$ is the disjoint union of the open sets $V_k=V_0+2\pi ik$ ($k\in\mathbb{Z}$), each mapped biholomorphically onto $D$ by $\exp$.
2. $\mathbb{C}$ is simply connected, so $\exp$ is a universal covering map.
3. A homeomorphism $\tau:\mathbb{C}\to\mathbb{C}$ satisfies $\exp\circ\tau=\exp$ if and only if $\tau(w)=w+2\pi ik$ for some $k\in\mathbb{Z}$; the deck group is isomorphic to $2\pi i\mathbb{Z}$.
4. For every continuous path $\gamma:[0,1]\to\mathbb{C}^\times$ and every $w_0$ with $e^{w_0}=\gamma(0)$, there is exactly one continuous $\tilde\gamma:[0,1]\to\mathbb{C}$ with $\exp\circ\tilde\gamma=\gamma$ and $\tilde\gamma(0)=w_0$. If $\gamma$ is closed, then $\tilde\gamma(1)-\tilde\gamma(0)\in2\pi i\mathbb{Z}$, and this difference depends only on the homotopy class of $\gamma$ with fixed endpoints, not on $w_0$. The map $[\gamma]\mapsto\tilde\gamma(1)-\tilde\gamma(0)$ is a group isomorphism $\pi_1(\mathbb{C}^\times,1)\to2\pi i\mathbb{Z}$ sending the class of $t\mapsto e^{2\pi it}$ to $2\pi i$.
5. Let $U\subseteq\mathbb{C}^\times$ be open and connected. A map $L:U\to\mathbb{C}$ is a logarithm branch on $U$ (continuous, with $e^{L(z)}=z$ on $U$) exactly when $L$ is a continuous section of $\exp$ over $U$; any two branches on $U$ differ by a constant in $2\pi i\mathbb{Z}$, every branch is holomorphic with $L'(z)=1/z$, and a branch exists on $U$ if and only if $\tilde\gamma(1)=\tilde\gamma(0)$ for every closed path $\gamma$ in $U$.

In particular, no logarithm branch exists on any connected open $U\subseteq\mathbb{C}^\times$ containing a circle $|z|=r$.

## Depends on

- [Holomorphic function](../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Simply connected space](../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md)
- [Path in a topological space](../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md)
- [The fundamental groupoid](../../../Topology/algebraic-topology/homotopy-theory/fundamental-groupoid.md): $\pi_1(\mathbb{C}^\times,1)$ is the group of arrows from $1$ to itself.
- [Branch of the complex logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Fundamental Group Mul Equiv Deck](../../../Topology/algebraic-topology/deck-transformation-groups/fundamental-group-mul-equiv-deck.md)
- [Analytic continuation along homotopic curves](../analytic-function-spaces/analytic-continuation-and-monodromy/continuation-along-homotopic-curves.md)
- [Branch of the complex logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/branch-of-the-complex-logarithm.md)

## Related topics

- Pinned Mathlib provides `Circle.isCoveringMap_exp` (the exponential covering map from $\mathbb{R}$ onto the unit circle) and the fundamental group of the circle.

## Sources

- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §5.3 and §8.1 (not read; unverified).
