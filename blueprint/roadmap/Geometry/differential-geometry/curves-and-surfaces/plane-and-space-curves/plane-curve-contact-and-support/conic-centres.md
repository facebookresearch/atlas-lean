# Curvature centres of real plane conics

The normals to a noncircular ellipse do not all focus at two fixed points. Each point of the ellipse has its own curvature centre, and following these centres produces a curve with four cusps. Here a *focal point based at a curve point* means the critical image of the normal map at that base, not a focus in the distance-sum description of a conic. Use standard oriented Euclidean coordinates; the parameter in each formula increases as written.

## Expansion

- For $c(t)=(A\cos t,B\sin t)$ with $A\ge B>0$, put $D=A^2\sin^2 t+B^2\cos^2 t$. The signed curvature is $AB/D^{3/2}$ and the centre is $((A^2-B^2)\cos^3 t/A,(B^2-A^2)\sin^3 t/B)$.
- For $A>B$ this scaled astroid has ordinary cusps at the centres based at the four axis endpoints, the only points of stationary curvature. For $A=B$ the entire centre path is constant, not a curve with four isolated cusps; every boundary point is stationary for curvature.
- Parametrise both hyperbola branches by $c(t)=(\epsilon A\cosh t,B\sinh t)$, $A,B>0$, $\epsilon=\pm1$. With $D=A^2\sinh^2 t+B^2\cosh^2 t$, the signed curvature is $-\epsilon AB/D^{3/2}$ and the centre is $(\epsilon(A^2+B^2)\cosh^3 t/A,-(A^2+B^2)\sinh^3 t/B)$. On either branch only $t=0$ is stationary for curvature; this is where its centre path has a cusp.
- On the parabola $(x,ax^2)$, $a\ne0$, the signed curvature in increasing $x$ is $2a/(1+4a^2x^2)^{3/2}$. The centre is $(-4a^2x^3,1/(2a)+3ax^2)$: the evolute has one cusp, based at the vertex, and is regular elsewhere.
- On all these real nondegenerate conics curvature is nonzero at every finite parameter, so each base has a finite centre even where its centre path is singular. Reversing the traversal reverses both signed curvature and left normal but does not change the centre at a given base.

## Depends on

- [Offsets and the path of curvature centres](offsets-and-centres.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, Orsay M1, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=324), §8.3, Proposition 8.9, pp. 322–324 and Ex. E.92, p. 324; see also the correction of E.92 on pp. 358–359 for a local graph parametrisation of the central conics. The exercise asks for the curvature and focal points; the explicit loci above result from substituting the indicated parametrisations in the curvature-centre formula.
