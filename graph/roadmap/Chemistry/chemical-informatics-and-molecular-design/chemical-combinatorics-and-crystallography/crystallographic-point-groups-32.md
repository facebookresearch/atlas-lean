# Classification of the 32 Crystallographic Point Groups

A finite group of orthogonal transformations of three-space preserves some lattice exactly when all its element orders lie in $\{1,2,3,4,6\}$, and up to conjugacy there are exactly 32 such crystal classes, 11 of them centrosymmetric.

Call a finite subgroup $P\leq O(3)$ crystallographic if there is a lattice $L=\mathbb{Z}v_1\oplus\mathbb{Z}v_2\oplus\mathbb{Z}v_3$, with $v_1,v_2,v_3$ a basis of $\mathbb{R}^3$, such that $gL=L$ for every $g\in P$. Two finite subgroups are equivalent (belong to the same geometric crystal class) if they are conjugate in $O(3)$.

**Theorem.**

1. A finite subgroup $P\leq O(3)$ is crystallographic if and only if every element $g\in P$ has order in $\{1,2,3,4,6\}$, equivalently if and only if $\operatorname{tr}(g)\in\mathbb{Z}$ for every $g\in P$.
2. There are exactly 32 conjugacy classes of crystallographic finite subgroups of $O(3)$.
3. Grouping these classes by the point group of the smallest lattice-symmetry group (holohedry) containing them gives exactly 7 crystal systems, containing respectively 2 (triclinic), 3 (monoclinic), 3 (orthorhombic), 7 (tetragonal), 5 (trigonal), 7 (hexagonal) and 5 (cubic) classes.
4. Exactly 11 of the 32 classes contain the inversion $-I$. Assigning to each crystallographic $P$ the class of the centrosymmetric group $P\cup(-I)P$ (equal to $P$ when $-I\in P$) partitions the 32 classes into exactly 11 Laue classes, each indexed by one of these 11 centrosymmetric classes.

## Context

The 32 crystal classes, written in Schoenflies or Hermann-Mauguin notation, are the possible macroscopic symmetries of crystals and govern tensor properties such as piezoelectricity and optical activity; the 11 Laue classes are the symmetries visible in diffraction intensities, which by Friedel's law are centrosymmetric.

## Depends on

None.

## Proof depends on

None.

## Expansion

Necessity follows from the crystallographic restriction: in a lattice basis each $g$ is an integer matrix, so its trace $\pm1+2\cos\theta$ is an integer, forcing the rotation angle $\theta$ into multiples of $\pi/3$ or $\pi/2$; an improper element of order $8$, $10$ or $12$ would have a non-integral trace. Sufficiency and the count use the classification of finite subgroups of $SO(3)$ (cyclic, dihedral, tetrahedral, octahedral, icosahedral), the restriction removing icosahedral groups and all cyclic or dihedral orders outside $\{1,2,3,4,6\}$, which leaves 11 proper groups; each finite subgroup of $O(3)$ is either proper, a direct product $K\times\{\pm I\}$, or of the form $H\cup(-I)(K\setminus H)$ with $H$ of index 2 in a proper group $K$, giving $11+11+10=32$ classes. One then exhibits an invariant lattice for each of the 32 groups. Prerequisites are the classification of finite rotation groups, the crystallographic restriction lemma, and the case enumeration of index-2 subgroups.

## Sources

- [International Tables for Crystallography Vol. A: Space-Group Symmetry (M. I. Aroyo ed.), 6th ed., IUCr/Wiley (2016), Ch. 3.2](https://doi.org/10.1107/97809553602060000114)
