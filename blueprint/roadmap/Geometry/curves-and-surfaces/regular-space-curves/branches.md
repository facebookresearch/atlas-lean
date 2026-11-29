# One branch of a parametrised curve

Nonzero velocity gives a coordinate along a small piece of a curve in Euclidean three-space: one component of the velocity is nonzero, so its position coordinate distinguishes nearby times. This identifies a branch, not necessarily a neighbourhood in the whole trace. At a crossing, two visits can give different tangents. Conversely, a bad choice of time or of defining equations can hide the regularity of an embedded line.

## Expansion

- For a $C^1$ map $r$ on an open interval, regularity means $r'(t)\ne0$ at each time; embedding additionally requires a homeomorphism onto the image with its subspace topology.
- Near any regular time, projection on a coordinate with nonzero derivative gives a $C^1$ inverse parameter for the restricted branch, which is a graph of two functions in that coordinate.
- The affine tangent to that branch at $p=r(t)$ is $p+\operatorname{im}Dr(t)$. It is the unique line through $p$ whose distance from $r(t+h)$ is $o(|h|)$.
- The oriented secant direction tends to $T=r'/\|r'\|$ (with the opposite limit from earlier times). A diffeomorphic change of parameter preserves the affine tangent and multiplies $T$ by the sign of the change's derivative at corresponding times.
- The regular periodic map $t\mapsto(\sin t,\sin 2t,0)$ has distinct tangent lines at the visits $0$ and $\pi$; its image is not an embedded curve at the origin.
- Stationary velocity can be removable by choosing another parametrisation of the image, as for $(t^3,0,0)$. It is not removable at the tip of the planar cusp $y^2=x^3$, whose two sides approach along the same half-line.
- The union of the two positive coordinate rays and their common endpoint admits a smooth traversal but no regular traversal through the vertex at an interior time: both coordinate functions attain minima there.
- For $C^1$ equations $f=g=0$ near a common zero $p$ in three-space, independent differentials give an embedded branch with tangent direction $\ker df_p\cap\ker dg_p$. Dependence need not indicate a singularity: replacing $g$ by $g^2$ leaves the trace unchanged.
- The unit sphere cut by $x^2+y^2+u x=0$ illustrates the rank test: $u=0$ leaves two points, $0<|u|<1$ gives two disjoint smooth loops, $|u|=1$ gives two crossing branches at one point of a regularly immersed loop, and $|u|>1$ gives one embedded loop.
- The plane traversal $t\mapsto(t+u\sin t,u\cos t)$ on the real line is smooth for all real $u$, regular exactly when $|u|\ne1$, and injective exactly when $|u|\le1$. A cusp at the transition is not a double point.

## Depends on

- [Velocity of a parametrised space curve](../f-ry-milnor-theorem/velocity.md)
- [Local graph coordinates for regular levels](../../differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [The two-sided oriented secant condition](../space-curves-with-a-tangent-line-at-every-point/has-tangent-line-at.md)

## Proof depends on

- [Local inversion of the coordinate with nonzero derivative](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §2.2, Th. 2.5, pp. 11–12, and §3.1, Prop. 3.1, pp. 65–66 (embedded local models and their tangent spaces).
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§1C–E, pp. 11–14, Exs. 1.5–1.9 and hints pp. 185–186; §3D, pp. 30–31 (contact of the tangent line).
