# Implication of a join dependency by a join dependency and functional dependencies is NP-complete

Fix a countably infinite set of values. A relation over a finite set $U$ of attributes is a finite, possibly empty,
set of tuples, each a map from $U$ to the values. A set $\Sigma$ of dependencies over $U$ implies a dependency $\tau$
over $U$, written $\Sigma \models \tau$, when $\Sigma$ [finitely implies](../../dependencies-and-the-chase/finitely-implies.md)
$\tau$ over that set of values: every relation over $U$ that satisfies every dependency of $\Sigma$ also satisfies $\tau$; satisfaction of a join dependency is as on the
[linked page](../../dependencies-and-the-chase/multivalued-and-join-dependencies/join-dependencies-and-multivalued-dependencies.md),
and that of a functional dependency as on [this page](../../functional-dependencies/holds-in.md).

Consider the decision problem whose input is a finite set $U$ of attributes, two join dependencies
$\sigma = \bowtie[X_1, \dots, X_n]$ and $\tau = \bowtie[Y_1, \dots, Y_k]$ over $U$ (so
$X_1 \cup \cdots \cup X_n = U$ and $Y_1 \cup \cdots \cup Y_k = U$) and a finite set $F$ of
[functional dependencies](../../functional-dependencies/fd.md) $X \to Y$ with $X, Y \subseteq U$, and which
asks whether $\{\sigma\} \cup F \models \tau$. This problem is NP-complete: it is in NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

## Remarks

The source's claims beyond the statement above. S. Abiteboul, R. Hull and V. Vianu state that the problem stays
NP-complete when $F$ is a single functional dependency (Theorem 8.4.13(a), p. 182), and their Exercise 8.30 (p. 190)
credits this form to C. Beeri and M. Y. Vardi, *On the complexity of testing implications of data dependencies*,
technical report, Department of Computer Science, Hebrew University of Jerusalem, 1980 (not read; unverified). The
only proof the book credits for this form is in that unrefereed report.

## Depends on

- [Join dependencies and multivalued dependencies](../../dependencies-and-the-chase/multivalued-and-join-dependencies/join-dependencies-and-multivalued-dependencies.md)
- [Finite implication of dependencies](../../dependencies-and-the-chase/finitely-implies.md)
- [Functional dependency](../../functional-dependencies/fd.md)
- [A functional dependency holds in a relation](../../functional-dependencies/holds-in.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Chasing tableau queries with functional and join dependencies](../../dependencies-and-the-chase/chasing-tableau-queries-with-functional-and-join-dependencie.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>: the countably infinite domain (§3.1, p. 30), finite relations (§3.3, p. 32), logical implication (Definition 8.2.3 and the paragraph after Example 8.2.4, p. 164) and join dependencies (Definition 8.3.1, p. 170).
- D. Maier, Y. Sagiv and M. Yannakakis, "On the complexity of testing implications of functional and join dependencies", *J. ACM* 28(4) (1981) 680–695, doi:10.1145/322276.322280 (not read; unverified).
- D. Maier, *The Theory of Relational Databases*, Computer Science Press, 1983; author's web copy <http://web.cecs.pdx.edu/~maier/TheoryBook/TRD.html>, §8.10 (p. 194), which records that implication of a join dependency by one join dependency and a set of functional dependencies is NP-hard, credited to Maier, Sagiv and Yannakakis (1981), and in NP.
- D. Maier and Y. Sagiv, "On the complexity of inferring join dependencies", technical report UIUCDCS-R-79-985, Department of Computer Science, University of Illinois at Urbana-Champaign, August 1979, <https://archive.org/details/oncomplexityofin985maie>, Section 3.3, Theorem 6 (pp. 17–19), with the 3-SAT reduction of Section 3.1 (pp. 9–15): the problem is NP-complete. The report is unrefereed.
