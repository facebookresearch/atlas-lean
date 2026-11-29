# How monotone bending separates circles of contact

Two tangent circles can bound nested discs and still share a point. A plane arc whose positive signed curvature decreases strictly gives a stronger comparison: the growing radius outpaces the displacement of the centre. The resulting gap keeps successive contact points apart even if the curve turns through several revolutions.

## Expansion

- On a smooth unit-speed interval with strictly decreasing $k>0$, set $r=1/k$ and let $C$ be the curvature centre. For $u<v$, the length of the centre path on $[u,v]$ equals $r(v)-r(u)$, even if $k'$ vanishes at individual parameters.
- The displacement satisfies $|C(v)-C(u)|<r(v)-r(u)$: wherever it moves, the centre follows the rotating normal, and cannot travel along a straight segment throughout $[u,v]$. Thus the **closed** osculating disc at $u$ is contained in the **open** disc at $v$. For positive strictly increasing curvature the inclusions run in the opposite order.
- For a compact such arc, the circles fill the closed annulus between the extreme circles, without pairwise intersections. A differentiable function on a neighbourhood of the annulus that is constant on each circle is constant throughout: its restriction to the original arc has zero derivative since that arc is tangent to its circle at every point.
- A smooth plane arc with strictly monotone signed curvature is injective. For curvature of one strict sign this follows from the disjoint circles. If the curvature changes sign, the osculating line at the unique zero separates the two families: each finite disc stays strictly on its own side, by nesting and passage to the limiting tangent half-plane.
- With positive strictly monotone curvature no line is tangent at two distinct parameters and no circle is tangent at three. A line tangent at two would touch two strictly nested discs without crossing either of their boundary circles. A third circle tangent to three nested boundaries cannot realise the required three tangencies. Allowing a change of curvature sign removes the line exclusion, even though simplicity survives.

## Depends on

- [Offsets and the path of curvature centres](offsets-and-centres.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=61), §6E, Lemma 6.11, Theorem 6.13, Ex. 6.15 and the annulus discussion, pp. 61–63; semisolution to 6.15, p. 192.
