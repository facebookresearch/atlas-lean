# Complexity of containment of conjunctive queries with arithmetic comparisons

Consider the containment decision problem for pairs $(Q_1, Q_2)$ of safe [conjunctive queries with arithmetic comparisons](conjunctive-queries-with-arithmetic-comparisons.md) of the same head arity over $(\mathbb{Q}, <)$, with built-in comparison atoms from $\{=, \ne, <, \le\}$ and rational constants encoded in binary.

1. In general, when both $Q_1$ and $Q_2$ may contain arithmetic comparisons, deciding whether $Q_1 \subseteq Q_2$ is $\Pi_2^p$-complete: it lies in $\Pi_2^p$, and every decision problem in $\Pi_2^p$ has a polynomial-time many-one reduction to it. Hardness already holds for constant-free Boolean queries whose only comparison predicate is $<$ (and likewise for $\le$ alone).
2. When $Q_1$ may contain arbitrary arithmetic comparisons from $\{=, \ne, <, \le\}$ and the containing query $Q_2$ is comparison-free, deciding whether $Q_1 \subseteq Q_2$ is NP-complete: it lies in NP, and every decision problem in NP has a polynomial-time many-one reduction to it; membership first brings $Q_1$ to the consistent form with implied equalities eliminated that Afrati, Li and Mitra assume for Theorem 4 and Corollary 2 (author PDF pp. 5, 11), using the satisfiability and implication tests of Guo, Sun and Weiss, which cover $\ne$ (Section 3.2, Theorem 3.2.1, p. 281, and Section 4.2, pp. 285-286).

## Depends on

- [Conjunctive queries with arithmetic comparisons](conjunctive-queries-with-arithmetic-comparisons.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)
- [The universal levels of the polynomial hierarchy](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pi-k.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Canonical-database criterion for containment of conjunctive queries with arithmetic comparisons](canonical-database-criterion-for-cqs-with-arithmetic-comparisons.md)
- [Chandra-Merlin containment criterion](conjunctive-queries-and-the-chandra-merlin-theor/contained-iff-hom.md)
- [CONJUNCTIVE QUERY CONTAINMENT is NP-complete](../../../../TheoryOfComputation/np-completeness/databases-and-concurrency/conjunctive-query-containment/conjunctive-query-containment-np-complet.md)
- [$\mathrm{QSAT}_k$ is $\Sigma_k^p$-complete, uniformly in $k$](../../../../TheoryOfComputation/completeness-other-classes/quantified-boolean-formulas-with-bounded-alterna/qsat-k-sigma-k-complete.md)

## Sources

- R. van der Meyden, "The complexity of querying indefinite data about linearly ordered domains", author's final manuscript (13 May 1996, <http://www.cse.unsw.edu.au/~meyden/research/jcss-final.ps>; published in *Journal of Computer and System Sciences* 54(1), 1997, pp. 113-135, <https://doi.org/10.1006/jcss.1997.1455>; extended abstract in *PODS* 1992, pp. 331-345 (not read; unverified)), Section 2, Propositions 2.2 and 2.10 (manuscript pp. 11, 18), Section 3, Proposition 3.1(1) and Theorem 3.3 (manuscript pp. 19, 22-23), and Section 7 (manuscript p. 40).
- A. Y. Levy, A. O. Mendelzon, Y. Sagiv and D. Srivastava, "Answering queries using views", *Proceedings of the 14th ACM Symposium on Principles of Database Systems (PODS)*, 1995, pp. 95-104, <https://doi.org/10.1145/212433.220198> (authors' copy at <https://ftp.cs.toronto.edu/db/papers/pods95LMSS.ps.Z>), Section 2.2 (p. 97).
- F. Afrati, C. Li and P. Mitra, "On containment of conjunctive queries with arithmetic comparisons", *Advances in Database Technology (EDBT 2004)*, LNCS 2992, Springer, 2004, pp. 459-476 (author PDF at <https://ics.uci.edu/~chenli/pub/edbt04-alm.pdf>), Table 1 (author PDF p. 3), Section 2.2 (author PDF pp. 7-8) and Section 4.2, Theorem 4 and Corollary 2 (author PDF p. 11; assumes consistent comparisons with implied equalities eliminated, Section 2, author PDF p. 5).
- F. Afrati, C. Li and P. Mitra, "Rewriting queries using views in the presence of arithmetic comparisons", *Theoretical Computer Science* 368(1-2), 2006, pp. 88-123, <https://doi.org/10.1016/j.tcs.2006.08.020> (author PDF at <https://ics.uci.edu/~chenli/pub/2006-alm.pdf>), Section 2.2 (author PDF p. 7) and Section 2.2.2, Table 2 (author PDF pp. 8-9).
- S. Guo, W. Sun and M. A. Weiss, "Solving satisfiability and implication problems in database systems", *ACM Transactions on Database Systems* 21(2), 1996, pp. 270-293 (author PDF at <https://users.cs.fiu.edu/~weiss/tods.pdf>), Section 3.2, Lemma 3.2.1 and Theorem 3.2.1 (pp. 280-281, satisfiability over the real domain for $\{\le, \ge, \ne\}$ with constants as range bounds) and Section 4.2 (pp. 285-286, constants replaced by ordered dummy variables for implication).
- A. Klug, "On conjunctive queries containing inequalities", Computer Sciences Technical Report #477, University of Wisconsin-Madison, May 1982, <https://research.cs.wisc.edu/techreports/1982/TR477.pdf>, Section 2 (pp. 7-8, graph $G(L)$ and derivation rules for $\{=, <, \le\}$, stated without proof; queries assumed consistent and reduced) and Section 3, Theorem 1 (p. 13) (published in *Journal of the ACM* 35(1), 1988, pp. 146-160 (not read; unverified)).
