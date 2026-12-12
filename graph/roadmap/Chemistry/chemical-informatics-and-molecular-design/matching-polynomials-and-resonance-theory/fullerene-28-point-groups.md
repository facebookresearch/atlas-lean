# Classification of Fullerene Point Groups

The full symmetry group of every fullerene is one of exactly $28$ point groups, and each of these $28$ groups is realized by some fullerene.

A fullerene graph $F$ is a finite $3$-connected $3$-regular plane graph all of whose faces are pentagons or hexagons. By Whitney's theorem its spherical embedding is unique up to reflection, so the automorphism group $\operatorname{Aut}(F)$ of the graph acts on the map. By Mani's realization theorem $F$ is the graph of a convex polyhedron in $\mathbb{R}^3$ whose isometry group induces exactly $\operatorname{Aut}(F)$; this identifies $\operatorname{Aut}(F)$ with a finite subgroup of $O(3)$, well defined up to conjugacy, called the point group of $F$.

Theorem. For every fullerene graph $F$ the point group of $F$ is conjugate in $O(3)$ to one of the following $28$ groups (Schoenflies notation):

$$
C_1,\ C_s,\ C_i,\ C_2,\ C_{2v},\ C_{2h},\ C_3,\ C_{3v},\ C_{3h},\ D_2,\ D_{2h},\ D_{2d},\ D_3,\ D_{3h},
$$

$$
D_{3d},\ S_4,\ S_6,\ D_5,\ D_{5h},\ D_{5d},\ D_6,\ D_{6h},\ D_{6d},\ T,\ T_d,\ T_h,\ I,\ I_h.
$$

Conversely, for each of these $28$ groups there is a fullerene graph whose point group is that group.

## Context

The point group determines orbital degeneracies, infrared and Raman selection rules and the number of distinct NMR environments of a fullerene, so this list fixes which spectroscopic patterns carbon cages can display. Here the point group means the maximal combinatorial symmetry; a real molecule may distort to a subgroup.

## Depends on

None.

## Proof depends on

- [Goldberg-Coxeter Classification of Icosahedral Fullerenes](goldberg-coxeter-icosahedral-fullerenes.md)

## Expansion

A non-identity rotation in the point group fixes two antipodal points of the sphere, each the centre of a vertex, an edge or a face, so its order divides $3$, $2$, $5$ or $6$; hence rotation orders lie in $\lbrace 2,3,5,6\rbrace$ and groups with $4$-fold rotation axes (including $O$ and $O_h$) are excluded. Running through the classification of finite subgroups of $O(3)$ and using that exactly $12$ pentagons must be permuted, a case analysis excludes the cyclic-type groups with $5$- or $6$-fold axes ($C_5$, $C_{5v}$, $C_{5h}$, $S_{10}$, $C_6$, $C_{6v}$, $C_{6h}$, $S_{12}$) because such a fullerene is forced to have perpendicular $2$-fold axes. Explicit fullerenes, found by enumeration and including the chiral and achiral Goldberg-Coxeter cages for $I$ and $I_h$, realize all $28$ groups. Prerequisites: Whitney uniqueness of embeddings, Mani's symmetric realization theorem, the classification of finite subgroups of $O(3)$, the fixed-point analysis of map automorphisms, the pentagon-orbit case analysis, and certified witness fullerenes for each group.

## Sources

- P. W. Fowler, D. E. Manolopoulos, D. B. Redmond, R. P. Ryan, Possible symmetries of fullerene structures, Chemical Physics Letters 202 (1993) 371-378. [doi:10.1016/0009-2614(93)90055-6](https://doi.org/10.1016/0009-2614%2893%2990055-6)
