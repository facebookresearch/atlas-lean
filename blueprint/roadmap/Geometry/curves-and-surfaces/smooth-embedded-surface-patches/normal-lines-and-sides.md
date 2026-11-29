# Normal lines with and without a global choice of side

The normal **line** is visible in every patch, even on a surface where no consistent arrow can be drawn on those lines. Projectors and changes of coordinates distinguish the sign-free data from the choice that must agree around loops.

## Expansion

- With $A=DX$ of rank two, $P=A(A^TA)^{-1}A^T$ projects orthogonally onto the column plane. On a regular scalar level with derivative row $B$, the same operator is $I-B^T(BB^T)^{-1}B$. These expressions agree across charts and give a smooth global projector even in the absence of a global unit normal.
- If $\nu$ is either local unit normal, $I-P=\nu\nu^T$; on the unit sphere this is $pp^T$ at $p$. More generally, for a nonempty compact smooth embedded hypersurface $M^n\subset\mathbb R^{n+1}$ without boundary, the map $x\mapsto(T_xM)^\perp$ to $\mathbb{RP}^n$ is smooth and onto. Local smooth unit normals represent the same projective point wherever they differ by sign. For each unit vector $v$, the height $x\mapsto v\cdot x$ attains a maximum on $M$; at any maximiser the normal line is $\mathbb R v$. For $n=2$ this gives every unoriented direction in three-space, without choosing a global unit normal.
- Under a chart transition $\phi$ the cross-product unit normal for $X\circ\phi$ differs from the one for $X$ at the corresponding point by $\operatorname{sgn}(\det D\phi)$. In oriented three-space, the surface admits an atlas with positive transition determinants exactly when the chart normals can be signed to glue to a global smooth unit normal.
- Given one global choice, all others are obtained by multiplying it by a sign constant on each connected component. A nonempty connected orientable surface has exactly two choices; a disconnected one has independent choices on its components if all are orientable.
- A single smooth defining function regular on its entire level supplies compatible local choices via its normalised gradient, also on disconnected levels. If instead a connected surface has a *constant* unit normal, the height in that direction is constant and the surface is contained in an affine plane.
- A sufficiently narrow embedded open Möbius strip has a smooth projector but no global unit normal. Along the middle circle a continuously chosen normal comes back with the opposite sign. Conversely, even a surface with a global normal need not separate space: the complement of an open planar disc is connected.

## Depends on

- [Recognising a sheet in a subset of space](recognising-a-sheet.md)
- [First-order contact and differentiation along a sheet](contact-and-velocity.md)
- [Reading lengths from a pair of parameters](length-in-parameters.md)

## Sources

- J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, 12 January 2011, [§2.2.1, Examples 2.9–2.13, pp. 88–89](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf#page=96).
- A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7, [§§8D and 9F, pp. 77–78 and 88–89](https://arxiv.org/pdf/2012.11814v7#page=88).
- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, [§8.2, Propositions 8.8 and 8.10, pp. 106–107](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf#page=112).
- F. Paulin, *Introduction topologique à la géométrie*, Orsay, 2025–2026, [Lemma 8.7, pp. 319–320](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=319).
- F. Paulin, *Géométrie différentielle élémentaire*, ENS, 2006–2007, [Exercise E.62, pp. 84 and 87](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf#page=84).
