# Minimum-weight triangulation is strongly NP-hard

Let the input be a finite noncollinear set $S\subseteq\mathbb{Q}^2$, with its coordinates encoded in binary. Finding a straight-line triangulation with vertex set exactly $S$ that minimizes the sum of its Euclidean edge lengths is strongly NP-hard. The threshold version is also strongly NP-hard under polynomial-time many-one reductions: given $S$ and a rational threshold $b$, decide whether some such triangulation has total edge length at most $b$. The reduction uses point sets on grids of dimensions polynomial in the size of the source instance.

## Depends on

- [Minimum-weight triangulation of a planar point set](minimum-weight-triangulation-of-a-planar-point-set.md)
- Strong NP-hardness and polynomial-time many-one reductions.

## Proof depends on

- [Positive planar 1-in-3-SAT is NP-complete](positive-planar-1-in-3-sat-is-np-complete.md), which supplies the source problem.
- [Length gap in the minimum-weight triangulation reduction](length-gap-in-the-triangulation-reduction.md), which separates satisfiable and unsatisfiable instances by a fixed positive gap.
- The threshold construction in Theorem 8.1. Approximating the edge lengths to sufficiently small absolute error bounds the error in each triangulation cost, and therefore also in a minimum over such costs. This lets the reduction put a rational threshold strictly inside the gap in polynomial time. On the resulting instances, an exact optimizer also decides the source problem: approximate the returned triangulation's length to less than the threshold's margin from either side of the gap.

## Remarks

This answers the polynomial-time question in TOPP Problem 1 unless [the complexity class $\mathrm{P}$](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md) equals $\mathrm{NP}$. The theorem establishes hardness, not membership in $\mathrm{NP}$ for the exact threshold problem.

The vertex set is fixed. Figure 1 of Mulzer and Rote gives an example where allowing additional Steiner vertices lowers the total length. TOPP separately asks whether the infimum over Steiner triangulations is attained; this theorem does not address that question.

## Sources

- Wolfgang Mulzer and Günter Rote, [*Minimum-Weight Triangulation is NP-hard*](https://doi.org/10.1145/1346330.1346336) (2008). In the [revised technical report](https://arxiv.org/pdf/cs/0601002), see §8, Theorem 8.1, p. 28, and Figure 1, p. 2, for the Steiner example.
- Joseph O’Rourke, [*Problem 1: Minimum Weight Triangulation*](https://topp.openproblem.net/p1), The Open Problems Project (entry revised 2006), “Statement,” “Status/Conjectures,” and “Partial and Related Results.”
