# Filtered complexes

An increasing filtration of a chain complex $C_\bullet$ is a nested family of subcomplexes $F_pC_\bullet$. The requirement $d(F_pC_n)\subseteq F_pC_{n-1}$ makes each quotient $F_pC_\bullet/F_{p-1}C_\bullet$ a chain complex. For the singular chain filtration $F_pC=C_\bullet(X_p;R)$ of a filtered space, these quotients are the relative chain complexes of successive subspaces.

The quotients make up the associated graded complex. With filtration degree $p$ and total degree $p+q$, the homological spectral sequence starts with

$$
E^0_{p,q} = (F_p C_{p+q})/(F_{p-1} C_{p+q}),
\qquad
E^1_{p,q}=H_{p+q}(F_p C_\bullet/F_{p-1} C_\bullet).
$$

A class on the first page has a representative in $F_pC_{p+q}$ whose boundary lies in $F_{p-1}C_{p+q-1}$. The next differential detects that boundary one level down. If the representative can be adjusted so that its boundary lies still lower, later pages detect the remaining obstruction. This is how the filtration records more than the homology of its individual quotients.

## Depends on

- [Singular homology](../singular-homology/README.md): singular chain complexes give a geometric example, and relative chains realize the successive quotients.

## Proof depends on

- [Relative singular homology](../singular-homology/relative-homology.md): the quotient description of relative chains identifies the successive subspace quotients.

## Sources

- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136), Chapter 5, on spectral sequences of filtered complexes.
