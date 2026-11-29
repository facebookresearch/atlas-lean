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
- Write the rational family in the complex plane as $z(t)=a e^{int}+e^{-imt}$, where $a=m/n$ is in lowest terms, $n>0$, and Paulin's parameter is $\theta=nt$. For $a>0$ this is the trace of a point on a unit circle rolling inside a circle of radius $1+a$: the centre turns through $\theta$ while the marked radius turns through $-a\theta$. Thus an outer-to-inner radius ratio $p/q$ gives $a=(p-q)/q$, not $p/q$.
- Three parameters collapse the classification. At $a=0$ or $a=-1$ the trace is a single point (a smooth zero-dimensional submanifold). At $a=1$ it is the segment $[-2,2]$ traced in both directions: its interior is smooth, and the endpoints are manifold points only if boundary is allowed.
- Otherwise $2\pi$ is the least period in $t$. Put $d=|m+n|$. The only stationary times modulo that period are $t=2\pi j/d$, giving $d$ distinct, singly visited cusps. The second and third derivatives there are independent, so each cusp has the local shape of $(u^2,u^3)$: it is a topologically embedded arc but not a regular $C^1$ arc.
- There is an exact test for a crossing. For some integer $j$, the reflected time $u=2\pi j/d-t$ must differ from $t$ modulo $2\pi$, and $e^{-i\pi nj/d}z(t)$ must be real. Indeed, equal radii force either a shift by $2\pi j/d$ or such a reflection, since $|z|^2=1+a^2+2a\cos((m+n)t)$. A shift rotates the nonzero point, so gives no second visit within a period. At a double visit the two radial velocities are nonzero and opposite while their angular velocities agree and are nonzero. Thus crossings are transverse, not retracings; away from crossings and cusps the trace is smoothly embedded.
- In these nondegenerate cases the whole trace is a topological circle exactly when $\min(|m|,n)=1$. Its polar angle is strictly monotone: $|z|^2(\arg z)'=na(a-1)(1-\cos((m+n)t))$. The term of larger modulus in $z$ gives the winding number, of absolute value $\min(|m|,n)$. One turn makes the trace a radial graph; more than one forces a repeated point, since a simple closed curve cannot wind that many times about the origin. Such a crossing has four local arms, so there is no topological submanifold there. In particular for $p/q>1$ in lowest terms, apart from the segment case $p/q=2$, the hypocycloid has $p$ cusps but is simple only for $q=1$ or $p-q=1$.

## Depends on

- [Velocity of a parametrised space curve](../f-ry-milnor-theorem/velocity.md)
- [Local graph coordinates for regular levels](../../differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [The two-sided oriented secant condition](../space-curves-with-a-tangent-line-at-every-point/has-tangent-line-at.md)

## Proof depends on

- [Local inversion of the coordinate with nonzero derivative](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §2.2, Th. 2.5, pp. 11–12, and §3.1, Prop. 3.1, pp. 65–66 (embedded local models and their tangent spaces); §2.5, Ex. E.22, p. 39 (rational family). The classification above is derived from the parametrisation posed in the exercise.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§1C–E, pp. 11–14, Exs. 1.5–1.9 and hints pp. 185–186; §3D, pp. 30–31 (contact of the tangent line).
