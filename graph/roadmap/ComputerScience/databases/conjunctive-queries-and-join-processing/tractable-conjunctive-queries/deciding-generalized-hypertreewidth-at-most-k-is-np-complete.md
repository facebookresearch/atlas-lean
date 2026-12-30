# Deciding generalized hypertreewidth at most k is NP-complete

Fix an integer $k \ge 2$. Deciding whether a given conjunctive query $q$ lies in $\mathrm{GHW}(k)$, that is, has
[generalized hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth-2.md) at most $k$, is
[NP-complete](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md). Equivalently, deciding
whether a finite hypergraph $H$ whose hyperedges are nonempty and cover every vertex satisfies $\mathrm{ghw}(H) \le k$
is NP-complete.

## Remarks

For $k = 1$, [$\mathrm{GHW}(1)$ is the class of acyclic conjunctive queries](generalized-hypertreewidth-one-is-acyclicity.md),
which are recognized with a join tree constructed in
[linear time](join-processing-proof-ingredients/join-trees-of-acyclic-cqs-in-linear-time.md).

## Depends on

- [GHW](../generalized-hypertree-decompositions/ghw.md)
- [Generalized Hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth-2.md)
- [Generalized hypertreewidth](../generalized-hypertree-decompositions/generalized-hypertreewidth.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Recognizing generalized and fractional hypertreewidth at most two is NP-complete](recognizing-ghw-and-fhw-at-most-two-is-np-complete.md)
- [3SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- G. Gottlob, M. Lanzinger, R. Pichler and I. Razgon, "Complexity Analysis of Generalized and Fractional Hypertree Decompositions", *Journal of the ACM* 68(5), Article 38 (2021), pp. 38:1–38:50, <https://doi.org/10.1145/3457374>, Section 1 (pp. 38:2–38:3), Theorem 3.2 (pp. 38:10–38:22), and Section 3, closing paragraph (p. 38:22, extending the reduction from $k = 2$ to every integer $k = 2 + \ell$ with $\ell \ge 1$).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 22.10 (p. 188) and the node-count bound after Theorem 22.9 (p. 189).
- G. Gottlob, Z. Miklós and T. Schwentick, "Generalized hypertree decompositions: NP-hardness and tractable variants", *Journal of the ACM* 56(6), Article 30 (2009), pp. 30:1–30:32, <https://doi.org/10.1145/1568318.1568320>, credited in Gottlob, Lanzinger, Pichler and Razgon (2021), Section 1 (p. 38:2) for the case $k \ge 3$ (not read; unverified).
