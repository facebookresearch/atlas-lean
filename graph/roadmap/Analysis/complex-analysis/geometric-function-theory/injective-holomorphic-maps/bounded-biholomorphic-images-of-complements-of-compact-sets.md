# Bounded biholomorphic images of complements of compact sets

Let $K\subset\mathbb C^n$ be compact and suppose $U=\mathbb C^n\setminus K$ is a domain. If $n\ge2$, then $U$ is not biholomorphic to a bounded domain. In contrast, if $n=1$ and $K$ has nonempty interior, then $U$ is biholomorphic to a bounded plane domain. The interior hypothesis is only for this second assertion.

## Depends on

- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md): the set removed from the whole space is compact, and its complement is assumed connected.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): a domain is a connected open set; this applies to $U$ and to the bounded target.
- [Interior of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): the planar assertion assumes that $K$ has nonempty interior.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): a bounded domain is a connected open set contained in a ball of finite radius. Nonempty interior of the planar compact set means that it contains an open disc of positive radius.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) and [Biholomorphic maps between open sets of the plane](../riemann-mapping-theorem/is-biholomorphic-on.md): a biholomorphism is a bijection holomorphic in both directions. In several variables holomorphy means complex Fréchet differentiability on the open set.

## Proof depends on

- [Hartogs extension theorem](../../several-complex-variables/hartogs-extension-theorem/hartogs-extension.md): for $n\ge2$, suppose a biholomorphism to a bounded domain existed. Each target coordinate would be a bounded holomorphic function on $U$. Apply Hartogs with ambient domain $\mathbb C^n$: its complement of $K$ is connected by hypothesis, so every coordinate extends to an entire function.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): each extension is bounded off $K$ by the original bound. If $K$ is nonempty, its continuous modulus attains a finite maximum on $K$ as well. Thus the extension is bounded everywhere, also when $K$ is empty.
- [An entire function of sublinear growth is constant](../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): restrict an extended coordinate to any complex line through the origin. The restriction $h(t)$ is entire and bounded, so $h(t)/t\to0$ as $|t|\to\infty$. It is constant, equal to its value at zero. The lines cover $\mathbb C^n$, so every coordinate is constant, contrary to injectivity on $U$.
- [Inverse of a Möbius transformation](../../mobius-transformations/inverse-of-a-mobius-transformation.md): in the plane take $a$ and $r>0$ with $\{|z-a|<r\}\subset K$. The map $w=1/(z-a)$ is a biholomorphism between the planes punctured at $a$ and at zero, with inverse $z=a+1/w$. Its restriction to $U$ therefore has open connected image, and every point of that image satisfies $|w|\le1/r$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=137), v4.5 (December 9, 2026), §4.3. The dimension contrast is posed as an exercise in Exercise 4.3.7(a)–(b), printed p. 137. For Hartogs extension see Theorem 4.3.1, p. 135; for the use of one-variable Liouville on complex lines see Exercise 1.2.13, p. 26. The inversion centered inside $K$ verifies part (b).
