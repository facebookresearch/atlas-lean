# A plurisubharmonic function attaining its maximum is constant

Let $U\subseteq\mathbb C^n$ be a domain, and let $u:U\to\mathbb R\cup\{-\infty\}$ be plurisubharmonic. If there is a point $p\in U$ such that $u(z)\le u(p)$ for every $z\in U$, then $u(z)=u(p)$ throughout $U$.

Here plurisubharmonicity means that $u$ is upper semicontinuous and its restriction to every complex affine line is subharmonic on the part of the line lying in $U$. The maximum is over the whole domain, not merely over a neighborhood of $p$.

## Depends on

- [Connected space](../../../Topology/general-topology/connectedness/connected-space.md): a domain is a nonempty connected open set.
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): upper semicontinuity says that for every real $a$ each point of $\{u<a\}$ is interior to this set relative to $U$.
- [Is Continuous Subharmonic On](../subharmonic-functions/is-continuous-subharmonic-on.md): use the disc comparison test on each line: any harmonic function continuous up to the circle and majorizing the slice there majorizes it inside. The slice itself need not be continuous or finite-valued.

## Proof depends on

- [Dirichlet problem on a disc](../poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): for a finite maximum $M$, take a circle in a line centered at a maximizing point, with its closed disc in $U$. If the slice is below $M$ somewhere on the circle, upper semicontinuity puts it below $M-\delta$ on an open arc for some $\delta>0$. Lower the constant boundary value $M$ by a continuous nonnegative bump supported on that arc, positive somewhere and at most $\delta$. The new data still majorize the slice; their Poisson extension therefore majorizes it in the disc.
- [Mean-value property of harmonic functions, and its converse](harmonic-on-nhd-iff-forall-average-close.md): the harmonic extension at the center equals its boundary mean (take interior concentric circles and pass to the boundary by continuity). The bump has positive mean, so this value is strictly less than $M$, a contradiction. Every such circle thus has value $M$ throughout.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): at a maximizing point choose a ball contained in $U$. Each other point of the ball lies on a circle centered there in the complex line through the two points, whose closed disc stays in the ball. Hence the maximum set is open.
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md): the maximum set is also relatively closed because its complement is $\{u<M\}$. Connectedness now gives the conclusion. If the maximum is $-\infty$, every value already equals it.

## Related topics

- [Strong maximum principle, local form](../subharmonic-functions/exists-ball-eq-of-is-max-on.md): the planar continuous case gives constancy on a ball around the point; here the conclusion is global on the connected domain and the data may take minus infinity.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=84), v4.5 (December 9, 2026), §2.4, printed p. 84, the line-restriction definition and the paragraph immediately before Exercise 2.4.18. The paragraph explicitly extends the maximum principle to plurisubharmonic functions; its proof is posed in Exercise 2.4.21 on that page. See also [Propositions 2.4.3–4, p. 81](https://www.jirka.org/scv/scv.pdf#page=81), for the planar submean and maximum principles. The disc-comparison argument above independently verifies the line step.
