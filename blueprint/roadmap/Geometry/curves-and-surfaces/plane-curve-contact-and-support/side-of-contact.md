# Comparing two branches on one side of a tangent

One-sided contact is an order between pieces of curves, not just an equality of tangent directions. Compare two smooth regular branches at interior parameters. At a common tangent, orient them in the same direction, take that direction as the horizontal axis and the left normal as positive height. This fixes the sign of every comparison below.

A moving line poses the opposite question: can it turn over without making *any* tangent contact? It may cross the trace transversely. Even a tangent at which the trace crosses the line is forbidden, although such a line does not support the trace.

## Expansion

- Local support means that one branch near the contact stays on one closed side of the other branch. Their tangent lines must agree: transverse branches pass from one open side to the other. Their velocity vectors can still point in opposite directions; reversing one traversal coorients them.
- At cooriented contact represent the branches by heights $f,g$ with $f(0)=g(0)=f'(0)=g'(0)=0$. If $f\ge g$ near zero, then $k_f\ge k_g$ at zero: the signed curvatures there are $f''(0)$ and $g''(0)$. With the order of heights reversed the curvature inequality is reversed too.
- Strict inequality $k_f>k_g$ at zero implies $f(x)>g(x)$ on both sides for all sufficiently small nonzero $x$. Equality of the two curvatures gives no such test: against $g=0$, the branches $f=x^4$ and $f=x^3$ respectively stay on one side and cross.
- If two simple unit-speed arcs agree in point and direction at arclength zero and $k_1(s)\ge k_0(s)$ throughout a common interval about zero, then branch 1 lies locally at or above branch 0. Here the input compares curvatures at equal arclengths, while the conclusion compares heights at equal horizontal coordinates.
- For a separating simple curve, global support at a contact requires the entire other curve to lie in one of its closed sides. Even the preceding ordering of curvature profiles over the full common parameter interval need not give global support when the lower-curvature curve is closed.
- Fix an origin and let $J$ rotate vectors to the left by $\pi/2$. An oriented affine line has unique coordinates $(u,h)\in S^1\times\mathbb R$: its forward direction is $u$ and its equation is $\langle x,Ju\rangle=h$. These coordinates give the space of oriented lines the topology of a cylinder. Reversing the *same* line sends $(u,h)$ to $(-u,-h)$, not generally to $(-u,h)$; the two points are not identified.
- Delete from the cylinder the locus of both orientations of every tangent line to the given trace. At a regular point $p$ with unit tangent $T$, its two forbidden points are $(T,\langle p,JT\rangle)$ and $(-T,-\langle p,JT\rangle)$; at a pointed tip with a common limiting tangent line, include that line too. A nontangent starting line can return with reversed orientation without a tangency exactly when its two representatives lie in the same path component of the complement. The intermediate lines may translate as well as rotate; only the initial and final geometric lines must coincide.
- In Paulin’s rounded bulb with a narrow neck and two feet extending to opposite sides, the starting line points right, horizontally below the trace. The two oriented tangent traces are disjoint simple loops, each missing some direction. Neither loop winds around the cylinder, so its two ends remain in one path component of the complement. The line can be moved farther down with either orientation to reach that component: reversal is possible.
- For the pointed peak between two low tails, and for the rounded hook that doubles back to a second tail on the same side, keep the same starting position below the trace. In each of these drawings a tangent trace goes from one horizontal orientation to its reverse at the same geometric tangent line. Following it by its orientation-reversed copy gives a circuit of odd winding, separating the two ends of the cylinder. Moving the starting line down with opposite orientations leads towards opposite ends, so reversal is impossible in both cases. These conclusions concern the depicted tangent loci, not all curves with a peak or a hook.

## Depends on

- [Path component of a point](../../../Topology/general-topology/path-component.md)
- [Velocity in the Euclidean plane](../hopf-s-umlaufsatz/velocity.md)
- [Signed curvature in arclength](../hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on

- [Strict second-derivative test applied to the height difference](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md)

## Sources

- F. Paulin, [*Géométrie différentielle élémentaire*, ENS, 2006–07](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=84), §3.9, Ex. E.64, p. 84 (three plane traces and the starting lines); solution sketch E.64, p. 88 (components of the cylinder after deleting tangents).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=64), §§7A–C, Observation 7.1, Proposition 7.3 and Ex. 7.4, pp. 64–66; semisolution to 7.4, p. 192.
