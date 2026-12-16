# Exact couples

An exact couple is an exact triangle $D\xrightarrow{i}D\xrightarrow{j}E\xrightarrow{k}D$ of graded abelian groups. The map $d=j\circ k$ on $E$ satisfies $d^2=0$ because $k\circ j=0$. In the derived couple, $D'=\operatorname{im} i$ and $E'=H(E,d)$.
The maps are $i'=i|_{D'}$, $j'(i(x))=[j(x)]$ and $k'([e])=k(e)$.
The derived couple is again exact. Exactness makes the formulas well defined: $j$ takes values in cycles
and sends $\ker i$ to boundaries, while $k$ sends $d$-cycles into
$\operatorname{im} i$ and kills $d$-boundaries. Repeating the construction
gives the successive pages and their differentials.

For an increasing filtration of a space by subspaces $X_p$, fix coefficients in an abelian group and take $D^1_{p,q}=H_{p+q}(X_p)$ and $E^1_{p,q}=H_{p+q}(X_p,X_{p-1})$. The maps are those of the long exact sequences of the pairs. In particular, $d_1$ is the boundary into $H_{p+q-1}(X_{p-1})$ followed by its map to the preceding relative group.

## Depends on

- [Exactness of sequences of groups](../../../Algebra/modules/exact-sequence-groups.md): the image of each map in the triangle is the kernel of the next.
- [The long exact sequence of a pair](../../../Topology/algebraic-topology/homology-cohomology/singular-homology-theory/singular-homology/homology-long-exact-sequence-pair.md): the exact couple of a filtration of spaces arranges these sequences in a single triangle.

## Proof sketch

For the filtered-space example, a relative cycle in
$(X_p,X_{p-1})$ has boundary in $X_{p-1}$. Its boundary class is
the connecting arrow. The three exactness assertions are exactly
the adjacent exactness assertions of the sequence of the pair.

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136.006), Chapter 5, “Spectral Sequences.”
- The Stacks Project, [Section 12.21, “Spectral sequences: exact couples”](https://stacks.math.columbia.edu/tag/011P), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`, Definition 12.21.1 and Lemma 12.21.2.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “Exact Couples,” for the exact couple of a filtration of spaces.
