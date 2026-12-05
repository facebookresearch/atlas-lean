# Subdivision carrier numbers with a face bound

Let $X$ be a topological space and $\mathcal U=(U_i)$ a family of subsets whose interiors cover $X$. For a singular simplex $\sigma:\Delta^n\to X$, let $m(\sigma)$ be the least nonnegative integer such that every closed geometric simplex of the $m(\sigma)$-fold barycentric subdivision of $\Delta^n$ has its $\sigma$-image in some $U_i$. These integers exist. For $n\geq1$ and $0\leq j\leq n$, the face inclusion $\delta_j:\Delta^{n-1}\to\Delta^n$ satisfies $m(\sigma\circ\delta_j)\leq m(\sigma)$. If $\sigma(\Delta^n)\subseteq U_i$ for some $i$, then $m(\sigma)=0$.

## Proof sketch

The diameter of the convex hull of the vertices is their largest
pairwise distance: write each point as a convex combination and
expand the difference of two such combinations as a weighted sum
of vertex differences. The vertices give the reverse inequality.
In a barycentric simplex the vertices are barycenters of nested
nonempty faces. If one face has vertex set $F\subseteq H$, then
$b_H-b_F$ is $1-|F|/|H|$ times the difference of the barycenter
of $H\setminus F$ and $b_F$ (zero when $F=H$). This bounds every
pairwise distance by $n/(n+1)$ times the original diameter, and
hence bounds the diameter of every closed subdivided simplex.
For $n\geq1$, iteration makes this bound tend to zero. A Lebesgue
number for the open cover $(\sigma^{-1}(\operatorname{int} U_i))_i$
of the compact standard simplex therefore gives a common depth
at which every geometric simplex has image in a cover member.
In degree zero the original point already lies in a member.

Take the least depth for this geometric condition with the original
$U_i$. It is not defined by the support of the signed chain after
cancellation. Barycentric subdivision restricts to the same
subdivision on every face: the flags of faces of the given face
are the flags in the full subdivision contained in that face.
This remains true after iteration, so any sufficient depth for
$\sigma$ is sufficient for its face. If $\sigma$ already has image
in a member of the cover, depth zero suffices.

## Depends on

- [Barycentric subdivision of singular chains](../../../not-yet-classified/operators/singular-barycentric-subdivision.md)

## Proof depends on

- [Affine support and mesh after barycentric subdivision](../../../not-yet-classified/geometry/barycentric-subdivision-chain-support-and-mesh.md)
- [Compactness of the standard simplex](../../../../Geometry/convex-geometry/topology-of-the-standard-simplex/compact-standard-simplex.md)
- [A geometric diameter bound subordinate to an open cover](../../../not-yet-classified/compact-cover/exists-pow-mul-diam-subordinate-of-compa.md)

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.1, Proposition 2.21 and its four-stage proof, pp. 119–124; the mesh and Lebesgue-number argument is on p. 123. Here the least depth refers to the geometric subdivision, not to the support of the signed singular chain after cancellation.
