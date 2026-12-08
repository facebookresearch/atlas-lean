# Reidemeister III homotopy invariance of the Khovanov complex

A Reidemeister III move on an oriented link diagram induces a bigraded chain-homotopy equivalence of Khovanov cochain complexes over every commutative ring $R$.

Let $D_1$ and $D_2$ be oriented link diagrams differing by a single Reidemeister III move (preserving $n_+$ and $n_-$). Splitting each $3$-crossing local cube along the crossing between the middle and lowest strands expresses $C(D_1; R)$ and $C(D_2; R)$ as mapping cones:

$$
C(D_1; R) \cong \operatorname{Cone}\bigl(C(D_{1,0}) \xrightarrow{f_1} C(D_{1,1})\bigr), \qquad C(D_2; R) \cong \operatorname{Cone}\bigl(C(D_{2,0}) \xrightarrow{f_2} C(D_{2,1})\bigr).
$$

In both cones, the $0$-resolution $D_{1,0}$ and $D_{2,0}$ each contain a local Reidemeister II configuration, while the $1$-resolutions $D_{1,1}$ and $D_{2,1}$ are planar-isotopic tangle diagrams with identical resolutions. Applying the strong deformation retract from Reidemeister II invariance to $C(D_{1,0})$ and $C(D_{2,0})$ replaces both cones by chain-homotopy equivalent cones on the same pair of complexes with identical connecting morphism (up to canonical isomorphism of the remaining vertices), yielding a bigraded chain-homotopy equivalence $C(D_1; R) \simeq C(D_2; R)$.

## Depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Reidemeister moves and Reidemeister's theorem](../combinatorial-link-polynomials/reidemeister-moves-and-theorem.md)
- [Homotopy equivalence of homological complexes](../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/chain-homotopy-equivalence.md)

## Proof depends on

- [Khovanov bigraded cochain complex and Khovanov homology](khovanov-bigraded-chain-complex.md)
- [Reidemeister II homotopy invariance of the Khovanov complex](khovanov-reidemeister-ii-invariance.md)
- [Gaussian elimination lemma for cochain complexes in an additive category](gaussian-elimination-lemma-for-complexes.md)

## Sources

- M. Khovanov, *A categorification of the Jones polynomial*, Duke Math. J. 101 (2000), no. 3, 359-426, Section 5.3, [doi:10.1215/S0012-7094-00-10131-7](https://doi.org/10.1215/S0012-7094-00-10131-7).
- D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*, Algebr. Geom. Topol. 2 (2002), 337-370, Section 3.5.3, [doi:10.2140/agt.2002.2.337](https://doi.org/10.2140/agt.2002.2.337).
