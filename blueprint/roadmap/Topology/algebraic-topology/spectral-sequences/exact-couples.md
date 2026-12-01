# Exact couples

An exact couple is an exact triangle $D\xrightarrow{i}D\xrightarrow{j}E\xrightarrow{k}D$ of graded groups. The map $d=j\circ k$ on $E$ satisfies $d^2=0$ because $k\circ j=0$. In the derived couple, $D'=\operatorname{im} i$ and $E'=H(E,d)$.
The maps are $i'=i|_{D'}$, $j'(i(x))=[j(x)]$ and $k'([e])=k(e)$.
Exactness makes the formulas well defined: $j$ takes values in cycles
and sends $\ker i$ to boundaries, while $k$ sends $d$-cycles into
$\operatorname{im} i$ and kills $d$-boundaries. Repeating the construction
gives the successive pages and their differentials.

For an increasing filtered chain complex, take $D^1_{p,q}=H_{p+q}(F_pC)$ and $E^1_{p,q}=H_{p+q}(F_pC/F_{p-1}C)$. The map $i$ comes from inclusion of filtered stages, $j$ comes from the quotient, and $k$ is the connecting homomorphism of the short exact sequence of complexes. Thus $d_1$ is the boundary into $H_{p+q-1}(F_{p-1}C)$ followed by its map to the preceding relative group.

## Depends on

- [Exactness of sequences of groups](../../../Algebra/modules/exact-sequence-groups.md): the image of each map in the triangle is the kernel of the next.
- [Filtered complexes](filtered-complexes.md): the successive quotients give the $E^1$ terms of the exact couple.

## Proof depends on

- [The long exact homology sequence of a short exact sequence of complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md): the inclusion, quotient, and connecting maps give the triangle for a filtered chain complex.

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136.006), Chapter 5, “Spectral Sequences.”
- The Stacks Project, [Section 12.21, “Spectral sequences: exact couples”](https://stacks.math.columbia.edu/tag/011P), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, Definition 12.21.1 and Lemma 12.21.2.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “Exact Couples,” for the exact couple of a filtration of spaces.
