# A planar subharmonic function equals its punctured upper limit

Let $U\subseteq\mathbb C$ be open and $u:U\to\mathbb R\cup\{-\infty\}$ subharmonic. Then for each $p\in U$,

$$u(p)=\limsup_{\substack{z\to p\\z\in U,\ z\ne p}}u(z).$$

Here subharmonic means upper semicontinuous and subject to harmonic comparison on closed discs in $U$: a continuous real majorant on the boundary that is harmonic in the disc and continuous on its closure also majorizes $u$ in the interior. The limit superior excludes $p$. The equality rules out an isolated upward jump, not all discontinuities.

## Depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the punctured upper limit is the infimum, over sufficiently small $r>0$, of the suprema on $0<|z-p|<r$. Only radii with the disc contained in $U$ are needed.
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): harmonic comparison uses real-valued harmonic functions on the interior of a disc; the subharmonic function itself need not be finite or continuous.

## Proof depends on

- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): a real constant is harmonic, since it is smooth and equals each of its ball averages. If the punctured upper limit were strictly below the finite value $u(p)$, a real constant strictly between them would majorize $u$ on a small circle about $p$. By disc comparison it would majorize $u(p)$ as well, a contradiction.
- [Interior of a subset](../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): upper semicontinuity puts $p$ in the relative interior of $\{u<a\}$ for every real $a>u(p)$. Its punctured upper limit is therefore at most $a$. If $u(p)=-\infty$, this holds for every real $a$, forcing the punctured upper limit to be $-\infty$.

## Related topics

- [Comparison of subharmonic and harmonic functions](subharmonic-comparison-with-harmonic-functions.md): the comparison theorem there assumes finite continuous data. Here disc comparison is part of the extended-real definition; continuity at the point is not assumed.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=190), v1.10 (November 5, 2026), §7.4.1, Proposition 7.4.4, printed p. 190; the proof is posed as Exercise 7.4.5 on that page. For upper semicontinuity and the disc-comparison definition see [Definition 7.4.1, pp. 187–188](https://www.jirka.org/ca/ca.pdf#page=187). The constant-majorant argument is an independent verification.
