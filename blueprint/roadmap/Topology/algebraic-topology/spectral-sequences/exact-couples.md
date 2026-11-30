# Exact couples

An exact couple is an exact triangle $D\xrightarrow{i}D\xrightarrow{j}E\xrightarrow{k}D$ of graded groups. The map $d=j\circ k$ on $E$ satisfies $d^2=0$ because $k\circ j=0$. The derived couple replaces $D$ by $\operatorname{im} i$ and $E$ by the homology of $(E,d)$. Repeating this construction gives the successive pages and their differentials.

For an increasing filtered chain complex, take $D^1_{p,q}=H_{p+q}(F_pC)$ and $E^1_{p,q}=H_{p+q}(F_pC/F_{p-1}C)$. The map $i$ comes from inclusion of filtered stages, $j$ comes from the quotient, and $k$ is the connecting homomorphism of the short exact sequence of complexes. Thus $d_1$ is the boundary into $H_{p+q-1}(F_{p-1}C)$ followed by its map to the preceding relative group. The same mechanism works for a filtration of spaces by using the long exact sequences of the successive pairs.

## Depends on

- [Filtered complexes](filtered-complexes.md): a short exact sequence for each neighboring pair of stages gives the long exact sequences from which the couple is built.

## Proof depends on

- [Long exact sequence of a pair](../singular-homology/homology-long-exact-sequence-pair.md): for a filtration of spaces, the inclusion, quotient, and connecting maps form the exact triangle.

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136), Chapter 5, on deriving exact couples.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, “Exact Couples,” for the exact couple of a filtration of spaces.
