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
- With $a=p/q-1>0$ and $p,q$ coprime positive integers, the trace of $a e^{i\theta}+e^{-ia\theta}$ is a hypocycloid: the path of a marked point on a unit circle as the circle rolls inside a fixed circle of radius $p/q$. After normalising the outer radius, the inner radii $q/p$ and $1-q/p$ give the same trace.
- At the exceptional ratio $p/q=2$ the formula reduces to $2\cos\theta$, a diameter run back and forth. The trace is smooth in the interior and is a manifold with boundary at its ends. In Paulin's formula the separate cases $a=0$ and $a=-1$ each give a single point.
- For $p/q>1$ other than $2$, put $\ell=\min(q,p-q)$. The real trace has $p$ ordinary cusps and $p(\ell-1)$ real ordinary double points; its other points are smooth. A cusp has the local shape $(u^2,u^3)$, hence is a topological arc but not a regular $C^1$ arc. At a real double point two branches cross transversely, giving four local arms.
- The nondegenerate rolling trace is therefore a topological circle precisely when $\ell=1$: the cusps are still arc neighbourhoods, and the count of real crossings vanishes exactly in this case.

## Depends on

- [Velocity of a parametrised space curve](../f-ry-milnor-theorem/velocity.md)
- [Local graph coordinates for regular levels](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [The two-sided oriented secant condition](../space-curves-with-a-tangent-line-at-every-point/has-tangent-line-at.md)

## Proof depends on

- [Local inversion of the coordinate with nonzero derivative](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §2.2, Th. 2.5, pp. 11–12, and §3.1, Prop. 3.1, pp. 65–66 (embedded local models and their tangent spaces); §2.5, Ex. E.22, p. 39 (the parametrisation, not a proof of its classification).
- Enrique Artal Bartolo and José Ignacio Cogolludo-Agustín, *On the topology of hypocycloids*, in *Mathematical physics and field theory: Julio Abad, in memoriam*, Prensas Universitarias de Zaragoza, 2009, 83–98; [author copy](https://riemann.unizar.es/geotop/WebGeoTo/Profes/jicogo/papers/julio.pdf), §§1–2, Eq. (1) and Prop. 2.1(ii), with the real-branch count in its proof. In their unit-outer-radius notation $N=p$ and $\ell=\min(q,p-q)$; the positive rolling family, not the general negative-$a$ family, is at issue here. See also Erich U. Catalán-Ramírez, [*Fundamental group of complex hypocycloids*](https://doi.org/10.1007/s13398-024-01644-6), Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat. 118 (2024), article 144, §2, Th. 5, p. 5 (ordinary affine cusps and nodes).
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§1C–E, pp. 11–14, Exs. 1.5 and 1.7–1.9 and hints pp. 185–186; §3D, pp. 30–31 (contact of the tangent line).
