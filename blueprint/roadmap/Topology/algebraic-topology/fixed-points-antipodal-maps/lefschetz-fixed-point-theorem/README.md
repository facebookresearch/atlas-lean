# Lefschetz fixed-point theorem

A continuous self-map of a finite polyhedron, or of a retract of one, has a fixed point if its Lefschetz number is nonzero. Here a finite polyhedron is the geometric realisation of a finite simplicial complex. The number is defined more widely: whenever the ordinary real [singular homology](../../homology-cohomology/singular-homology-functor.md) groups of $X$ are finite dimensional and vanish in sufficiently high degrees, set

$$L(f)=\sum_{j\geq 0}(-1)^j\operatorname{tr}\big(f_*:H_j(X;\mathbb R)\to H_j(X;\mathbb R)\big).$$

It depends only on the homotopy class of $f$. Finiteness makes the sum meaningful; it does not by itself force a fixed point, even on a compact connected space.

## Why a fixed-point-free map has zero trace sum

For a chain endomorphism of a bounded complex of finite-dimensional vector spaces, the alternating trace on chains equals the alternating trace on homology. Indeed, write $C_j,Z_j,B_j,H_j$ for the chains, cycles, boundaries and homology in degree $j$. The trace in $C_j$ is the sum of the traces on its invariant subspace $Z_j$ and its quotient $B_{j-1}$. In turn, the trace in $Z_j$ is the sum on $B_j$ and $H_j$. Each boundary space occurs twice with opposite signs in the alternating sum. We apply this identity to the finite simplicial chains of the polyhedron, **not** to its generally infinite-dimensional singular chain groups; these [cellular chains compute singular homology](../../homology-cohomology/cellular-homology.md).

Suppose $f$ has no fixed point on a nonempty finite polyhedron. In a compatible metric the continuous displacement $d(x,f(x))$ has a positive minimum $\delta$. Subdivide the target until its simplex stars are small enough for simplicial approximation to give an error less than $\delta/3$. Subdivide the domain further, so that the resulting simplicial approximation $g:K\to L$ is defined on simplices of diameter less than $\delta/3$; here $K$ subdivides $L$ and $g$ is homotopic to $f$. No simplex $\sigma$ of $K$ meets $g(\sigma)$: if $x$ and $g(x)$ both belonged to $\sigma$, their distance plus the approximation error would give $d(x,f(x))<2\delta/3$.

On chains, first apply $g_\#:C(K)\to C(L)$ and then subdivide back to $C(K)$. The image of an oriented simplex is supported on $g(\sigma)$ or is zero, so its own diagonal coefficient vanishes. Thus every chain trace is zero. Subdivision induces the identity under the natural homology identification, and $g\simeq f$, so the trace identity gives $L(f)=0$. For a retract $r:P\to X$ of a finite polyhedron with inclusion $i$, use $ifr:P\to P$. Its fixed points are precisely the images of fixed points of $f$. Degree by degree, $r_*i_*=1$ and cyclicity of trace give $\operatorname{tr}(i_*f_*r_*)=\operatorname{tr}(f_*)$. This proves the retract case as well.

## Two consequences

On $S^n$, $n\geq 1$, the trace in degree zero is $1$ and in degree $n$ it is $\deg f$. Hence a fixed-point-free self-map must have degree $(-1)^{n+1}$, the degree of the antipodal map. On a closed connected orientable surface of genus $g\geq 2$, the Betti numbers are $1,2g,1$. A self-map homotopic to the identity has Lefschetz number $2-2g\ne0$ and therefore has a fixed point.

The finite-polyhedron and retract theorem and its simplicial proof are in Allen Hatcher, [*Algebraic Topology*, §2.C, Theorem 2C.3, pp.179–181](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=188). His trace on integral homology modulo torsion agrees here with the real trace by extension of scalars. Frédéric Paulin gives the chain trace identity and the sphere and surface applications in [*Topologie algébrique élémentaire*, E.85(4–5), pp.178–179](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), with [indications on pp.193–194](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193).

## Worked example

- [A fixed-point-free homeomorphism with Lefschetz number one](compact-double-limit-spiral.md)
