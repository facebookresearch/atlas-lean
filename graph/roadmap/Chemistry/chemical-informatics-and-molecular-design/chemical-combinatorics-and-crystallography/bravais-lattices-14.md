# Classification of the 14 Bravais Lattices

Three-dimensional lattices fall into exactly 14 Bravais types, distributed among 7 lattice systems, when classified by the integral conjugacy class of their full symmetry group; planar lattices fall into exactly 5 types.

Let $d\in\{2,3\}$. A lattice is a subgroup $L=\mathbb{Z}v_1\oplus\cdots\oplus\mathbb{Z}v_d\subset\mathbb{R}^d$ with $v_1,\dots,v_d$ a basis of $\mathbb{R}^d$. Its holohedry is the finite group $P(L)=\{g\in O(d): gL=L\}$. Writing $P(L)$ in the basis $v_1,\dots,v_d$ gives a finite subgroup $B(L)\leq GL(d,\mathbb{Z})$ (the Bravais group), well defined up to $GL(d,\mathbb{Z})$-conjugacy. Two lattices $L,L'$ have the same Bravais type if $B(L)$ and $B(L')$ are conjugate in $GL(d,\mathbb{Z})$; they lie in the same lattice system if $P(L)$ and $P(L')$ are conjugate in $O(d)$.

**Theorem.**

1. For $d=3$ there are exactly 14 Bravais types and exactly 7 lattice systems, with 1 type in the triclinic system (aP), 2 in the monoclinic (mP, mS), 4 in the orthorhombic (oP, oS, oI, oF), 2 in the tetragonal (tP, tI), 1 in the rhombohedral (hR), 1 in the hexagonal (hP) and 3 in the cubic system (cP, cI, cF).
2. For $d=2$ there are exactly 5 Bravais types: oblique, primitive rectangular, centred rectangular, square and hexagonal.

## Context

Bravais types are the possible translational frameworks of crystals and determine the conventional unit cells and centring symbols used throughout structure determination; every space group has a translation lattice of one of these types.

## Depends on

None.

## Proof depends on

- [Classification of the 32 Crystallographic Point Groups](crystallographic-point-groups-32.md)

## Expansion

First show that a holohedry always contains $-I$ and is one of the 7 centrosymmetric groups $\bar{1}$, $2/m$, $mmm$, $4/mmm$, $\bar{3}m$, $6/mmm$, $m\bar{3}m$, using the list of 32 crystallographic point groups and the fact that the holohedry is maximal among point groups preserving the given metric. For each holohedry one determines, via reduction theory of positive definite quadratic forms (Selling or Buerger reduction), all $GL(3,\mathbb{Z})$-classes of integral representations that arise as full lattice symmetry groups, discarding those that are proper subgroups of a larger lattice symmetry. The centring analysis shows, for example, that a C-centred tetragonal lattice is a primitive tetragonal lattice in a smaller cell, which is why only 14 types survive. The planar case is the analogous reduction for binary forms. Prerequisites are reduction theory of quadratic forms, integral conjugacy of finite matrix groups, and the 7-holohedry lemma.

## Sources

- [International Tables for Crystallography Vol. A: Space-Group Symmetry (M. I. Aroyo ed.), 6th ed., IUCr/Wiley (2016), Ch. 3.1](https://doi.org/10.1107/97809553602060000114)
