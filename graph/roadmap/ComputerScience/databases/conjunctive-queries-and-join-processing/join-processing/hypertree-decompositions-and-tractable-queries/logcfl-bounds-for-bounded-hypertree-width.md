# LOGCFL bounds for queries of bounded hypertree width

This node collects the complexity results of Gottlob, Leone and Scarcello on hypertree width.
For each fixed $k \ge 1$:

- deciding whether a Boolean conjunctive query is true on a database, given a hypertree decomposition of
  the query of width $k$, is LOGCFL-complete (Theorem 4.6);
- deciding whether a conjunctive query has hypertree width at most $k$ is in LOGCFL (Theorem 5.15;
  Scarcello, §3);
- a hypertree decomposition in normal form of width at most $k$ of a conjunctive query, when one
  exists, is computed in the functional version of LOGCFL, by an $\mathrm{L}^{\mathrm{LOGCFL}}$
  transducer (Theorem 5.17, with the correspondence stated before it between normal-form decompositions
  of width at most $k$ and accepting computation trees; Scarcello, §3);
- deciding whether a Boolean conjunctive query of hypertree width at most $k$ is true on a database, with
  no decomposition supplied, is LOGCFL-complete (Corollary 5.18).

## Expansion

A sound expansion has separate pages for each of the four results above, and a page for each
prerequisite their statements and proofs use:

- the class LOGCFL (the decision problems logspace-reducible to a context-free language) and its closure
  under logspace reductions and under reductions computed in its functional version;
- logspace transducers with a LOGCFL oracle, the functional version of LOGCFL;
- LOGCFL-completeness of the evaluation of Boolean acyclic conjunctive queries, which the source credits
  to the authors' earlier work on acyclic queries (§2.1, item 1 of the list of properties of acyclic
  queries).

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)
- [Hypertree decompositions in normal form](hypertree-decompositions-in-normal-form.md)

## Proof depends on

- [An acyclic Boolean query from a hypertree decomposition](acyclic-boolean-query-from-a-hypertree-decomposition.md)
- [Every hypertree decomposition has a normal form of the same width](normal-form-of-a-hypertree-decomposition.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §2.2 (the class LOGCFL), §4.2, Theorem 4.6, and §5.2, Theorems 5.15
  and 5.17 and Corollary 5.18.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §3, the paragraph on the complexity of
  hypertree width at most $k$.
