# Counting the sheets of a surface normal map

A unit vector specifies a **directed** normal, not just a tangent plane. Let $M$ be a smooth connected compact embedded surface without boundary in oriented Euclidean three-space, and choose a smooth unit normal $N$. Orient $M$ so that $(e_1,e_2,N)$ is positive for a positive tangent basis; orient the unit sphere by its outward normal. At $p$ the two tangent planes of the map $N:M\to S^2$ are then the same oriented vector space, $N(p)^\perp$. This makes the sign of a sheet visible from the curvature of the surface.

## Expansion

- With the shape operator written $S_p=-dN_p$ under the plane identification, the oriented determinant of $dN_p$ is $K(p)=\det S_p$: both tangent directions change sign when passing from $dN$ to $-dN$. A sheet over a regular direction preserves orientation at an elliptic preimage and reverses it at a hyperbolic one.
- If $a$ is a regular value, its fibre is finite. One can shrink a disc about $a$ so that its preimage consists of disjoint sheets, one mapped diffeomorphically onto the disc for each point of the fibre: compactness excludes additional sheets entering from outside the chosen inverse charts.
- Let $n_+(a)$ and $n_-(a)$ count those preimages with $K>0$ and $K<0$. Then $n_+(a)-n_-(a)=\deg N$, independent of the regular value. Indeed a smooth two-form supported on the little disc and normalised to have integral one pulls back with integral $+1$ or $-1$ on each sheet. The ordinary fibre size is instead $n_+(a)+n_-(a)$.
- Directions $a$ for which **both** $a$ and $-a$ are regular form an open set of full spherical area. Discard the image of $\{K=0\}$ and its antipodal image: each is compact and has area zero by Sard's theorem in sphere charts. Each fibre separately has signed count $\deg N$; their ordinary sizes need not enter this equality.
- Replacing $N$ by $-N$ with the source orientation fixed composes the map with the orientation-reversing antipode of $S^2$ and negates its degree. Orienting the source by the **new** normal reverses it too, so the compatible degree is unchanged. This is why an inward normal is not, by itself, a counterexample to the signed count.

## Depends on

- [The normal derivative on tangent vectors to a regular level](level-set-second-fundamental-form.md)
- [Critical values have measure zero in Euclidean target charts](../../differential-topology/sard-s-theorem/sard-theorem.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=247), M1 Orsay, 2025–26, E.84, pp. 247–248 (compatible normal and the antipodal map); §8.4, p. 325 (product of the principal curvatures).
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=56), ch. 6 §4, Thm. 4.1 and its proof, pp. 56–57 (local sheets, degree by integration and the tangent-plane identification); p. 58 (simultaneously regular opposite normals).
