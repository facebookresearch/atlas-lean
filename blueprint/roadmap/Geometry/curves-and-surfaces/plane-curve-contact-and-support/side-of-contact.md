# Comparing two branches on one side of a tangent

One-sided contact is an order between pieces of curves, not just an equality of tangent directions. Compare two smooth regular branches at interior parameters. At a common tangent, orient them in the same direction, take that direction as the horizontal axis and the left normal as positive height. This fixes the sign of every comparison below.

## Expansion

- Local support means that one branch near the contact stays on one closed side of the other branch. Their tangent lines must agree: transverse branches pass from one open side to the other. Their velocity vectors can still point in opposite directions; reversing one traversal coorients them.
- At cooriented contact represent the branches by heights $f,g$ with $f(0)=g(0)=f'(0)=g'(0)=0$. If $f\ge g$ near zero, then $k_f\ge k_g$ at zero: the signed curvatures there are $f''(0)$ and $g''(0)$. With the order of heights reversed the curvature inequality is reversed too.
- Strict inequality $k_f>k_g$ at zero implies $f(x)>g(x)$ on both sides for all sufficiently small nonzero $x$. Equality of the two curvatures gives no such test: against $g=0$, the branches $f=x^4$ and $f=x^3$ respectively stay on one side and cross.
- If two simple unit-speed arcs agree in point and direction at arclength zero and $k_1(s)\ge k_0(s)$ throughout a common interval about zero, then branch 1 lies locally at or above branch 0. Here the input compares curvatures at equal arclengths, while the conclusion compares heights at equal horizontal coordinates.
- For a separating simple curve, global support at a contact requires the entire other curve to lie in one of its closed sides. Even the preceding ordering of curvature profiles over the full common parameter interval need not give global support when the lower-curvature curve is closed.

## Depends on

- [Velocity in the Euclidean plane](../hopf-s-umlaufsatz/velocity.md)
- [Signed curvature in arclength](../hopf-s-umlaufsatz/signed-curvature.md)

## Proof depends on

- [Strict second-derivative test applied to the height difference](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7#page=64), §§7A–C, Observation 7.1, Proposition 7.3 and Ex. 7.4, pp. 64–66; semisolution to 7.4, p. 192.
