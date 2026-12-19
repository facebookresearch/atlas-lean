# Implication of a join dependency by multivalued dependencies is NP-hard

Fix a countably infinite set of values. A relation over a finite set $U$ of attributes is a finite, possibly empty,
set of tuples, each a map from $U$ to the values. A set $\Sigma$ of dependencies over $U$ implies a dependency $\tau$
over $U$, written $\Sigma \models \tau$, when $\Sigma$ [finitely implies](../../dependencies-and-the-chase/finitely-implies.md)
$\tau$ over that set of values: every relation over $U$ that satisfies every dependency of $\Sigma$ also satisfies $\tau$; satisfaction of multivalued and join dependencies is as on the
[linked page](../../dependencies-and-the-chase/multivalued-and-join-dependencies/join-dependencies-and-multivalued-dependencies.md).

Consider the decision problem whose input is a finite set $U$ of attributes, a finite set $\Sigma$ of multivalued
dependencies $X \twoheadrightarrow Y$ over $U$ (with $X, Y \subseteq U$) and a join dependency
$\tau = \bowtie[Y_1, \dots, Y_k]$ over $U$ (so $Y_1 \cup \cdots \cup Y_k = U$), and which asks whether
$\Sigma \models \tau$. This problem is NP-hard: every decision problem in [NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
has a [polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
to it.

## Depends on

- [Join dependencies and multivalued dependencies](../../dependencies-and-the-chase/multivalued-and-join-dependencies/join-dependencies-and-multivalued-dependencies.md)
- [Finite implication of dependencies](../../dependencies-and-the-chase/finitely-implies.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Chasing tableau queries with functional and join dependencies](../../dependencies-and-the-chase/chasing-tableau-queries-with-functional-and-join-dependencie.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>: the countably infinite domain (§3.1, p. 30), finite relations (§3.3, p. 32), logical implication (Definition 8.2.3 and the paragraph after Example 8.2.4, p. 164), join and multivalued dependencies (Definitions 8.3.1 and 8.3.2, p. 170), Theorem 8.4.13(b) (p. 182), and Exercise 8.30 (p. 190), which asks for its proof and credits it to P. C. Fischer and D.-M. Tsou, "Whether a set of multivalued dependencies implies a join dependency is NP-hard", *SIAM J. Comput.* 12(2) (1983) 259–266, doi:10.1137/0212015 (not read; unverified).
- D. Maier, *The Theory of Relational Databases*, Computer Science Press, 1983; author's web copy <http://web.cecs.pdx.edu/~maier/TheoryBook/TRD.html>, §8.10 (p. 194), which records the same NP-hardness and credits it to D.-M. Tsou, *Analysis of the Logical Design in Relational Databases*, doctoral dissertation, Pennsylvania State University, October 1980 (not read; unverified).
