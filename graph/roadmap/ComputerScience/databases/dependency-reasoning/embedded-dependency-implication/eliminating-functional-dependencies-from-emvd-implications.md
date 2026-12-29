# Eliminating functional dependencies from an implication of an embedded multivalued dependency

Code attributes by natural numbers. From a finite universe $U$, a finite set $H$ of
[functional dependencies](../../functional-dependencies/fd.md) and
[embedded multivalued dependencies](embedded-multivalued-dependency.md) over $U$ and an embedded multivalued dependency
$F$ over $U$, one can compute a finite universe $U^\# \supseteq U$, which depends only on $U$, and a finite set
$H^\#$ of embedded multivalued dependencies over $U^\#$ with the following property: every relation over $U$ in
which every functional dependency of $H$ [holds](../../functional-dependencies/holds-in.md) and every embedded
multivalued dependency of $H$ is satisfied also satisfies $F$ if and only if every
relation over $U^\#$ that satisfies $H^\#$ satisfies $F$, and the same equivalence holds with only finite relations
on both sides.

## Depends on

- [Functional dependency](../../functional-dependencies/fd.md)
- [A functional dependency holds in a relation](../../functional-dependencies/holds-in.md)
- [Embedded multivalued dependency](embedded-multivalued-dependency.md)

## Sources

- C. Herrmann, *Corrigendum to "On the undecidability of implications between embedded multivalued database dependencies"*, Inform. and Comput. 204 (2006) 1847–1851, doi:10.1016/j.ic.2006.09.002; author's copy <https://www2.mathematik.tu-darmstadt.de/~herrmann/coremvd.pdf>, Theorem 3 and the remark after it (p. 1848: similar implications, $U^\#$ depending only on $U$), proved on pp. 1849–1851 through Theorem 4 (p. 1849, a special case of Theorem 7 of C. Beeri and M. Y. Vardi, *A proof procedure for data dependencies*, J. ACM 31 (1984) 718–741 (not read; unverified)) and Lemmas 5 to 7.
