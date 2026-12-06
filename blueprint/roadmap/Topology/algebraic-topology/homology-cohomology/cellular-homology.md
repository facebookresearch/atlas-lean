# Cellular chains compute singular homology

For a CW complex $X$ and an abelian group $G$, the homology of the
cellular chain complex $C_*^{\mathrm{cell}}(X;\mathbb Z)\otimes G$ is
$H_*(X;G)$. In degree zero both sides are unreduced. The isomorphisms
are natural for cellular maps.

## Depends on

- [The cellular chain complex](cellular-chain-complex.md): its differential is the composite of connecting and relative inclusion maps for successive skeleta.
- [Singular homology with coefficients](singular-homology-functor.md): the comparison is natural in the space.

## Proof depends on

- [The long exact sequence of a pair](singular-homology/homology-long-exact-sequence-pair.md): it identifies the kernels and images of the cellular differentials in the integral argument.

## Expansion

Construct the same lift-and-boundary maps with coefficients in $G$:
the singular chain sequences of the skeletal pairs are split in each
degree before tensoring. Isolate the computation of $H_k(X^n,X^{n-1};G)$ (zero for $k\ne n$, one
copy of $G$ per cell for $k=n$), and prove that the same cellular boundary
matrix acts with coefficients in $G$. Show that singular homology in degree
$n$ is determined by the $(n+1)$-skeleton, using the exact sequences and,
for an infinite CW complex, the fact that a compact subset lies in a
finite subcomplex. The skeletal comparison maps give naturality.

## Making a prescribed homology group from cells

A cell can impose a relation on a cycle. Start with $S^n$, $n\geq1$, with one vertex and one oriented $n$-cell. Glue an $(n+1)$-disk to it by a map $f:S^n\to S^n$ of degree $d$. In the disk pair the connecting map takes the oriented relative disk class to its oriented boundary class. Naturality sends this to $f_*[S^n]=d[S^n]$ in the target sphere. Thus the only possibly nonzero differential between positive cellular degrees is

$$
C_{n+1}=\mathbb Z\xrightarrow{\ d\ } C_n=\mathbb Z.
$$

For $n=1$ the sphere cell is a loop, so its two ends cancel in $C_0$. If $d\ne0$, the new space has $H_n=\mathbb Z/|d|\mathbb Z$ and no other positive integral homology. If $d=0$, the old generator survives **and** the new cell gives $H_{n+1}=\mathbb Z$. To realise just one free generator in degree $n$, keep the sphere and omit the disk. All these spaces are connected, so ordinary $H_0=\mathbb Z$.

With $k\geq1$ disks on the same sphere the differential is the row $(d_1,\ldots,d_k):\mathbb Z^k\to\mathbb Z$. A nonzero row can be taken by an integral change of source basis to $(g,0,\ldots,0)$, where $g=\gcd(|d_1|,\ldots,|d_k|)$. Hence $H_n=\mathbb Z/g\mathbb Z$ and $H_{n+1}=\mathbb Z^{k-1}$. A zero row gives $\mathbb Z$ and $\mathbb Z^k$, respectively. In dimension $n=1$ the attaching loops impose the relations $a^{d_i}=1$ on one generator, so the fundamental group too is the cyclic cokernel. For $n\geq2$ the one-skeleton is a point and the space is simply connected.

To realise a finitely generated abelian group $G$ in one degree, decompose it into free and finite cyclic summands. Wedge one $S^n$ per free summand and one sphere with a single degree-$m$ attachment per summand of order $m\geq2$. Such a map is obtained from $z\mapsto z^m$ on the circle by **$n-1$ suspensions**; the reduced suspension isomorphism preserves degree. Take a point for $G=0$. The blocks now attach to *separate* spheres, so their reduced cellular complexes add directly. This gives a finite, hence compact, path-connected CW model with reduced integral homology $G$ in degree $n$ and zero elsewhere. It is simply connected for $n\geq2$; no such assertion holds for nonzero $G$ in degree one. The notation $M(G,n)$ describes the required homology, not a classification of spaces by homology.

For a sequence $G_1,G_2,\ldots$ of finitely generated abelian groups, take the CW wedge of these one-vertex models, one for each degree. Its positive chain groups and differentials are direct sums of the individual blocks, since each chain has finite support and all attaching maps stay in their own summands. Thus $H_p=G_p$ for each $p\geq1$. The wedge has the weak CW topology; the construction does not assert compactness across infinitely many nontrivial summands.

See Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=161), E.72 (p.161, hint p.163) and E.83 (p.177, solution pp.188–189); Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=152), Examples 2.40–2.41, printed pp.143–144.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.2, “Cellular Homology,” Theorem 2.35, and “Homology with Coefficients”.
- Tau Ceti, [Algebraic topology of spaces and manifolds](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/AlgebraicTopology/README.md), §4.6 (the differential of a degree-map attachment, up to the choice of cell generators).
