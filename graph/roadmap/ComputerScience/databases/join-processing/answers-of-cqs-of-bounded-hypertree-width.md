# Answers of conjunctive queries of bounded hypertree width

Fix $k \ge 1$. There is an algorithm that, given a conjunctive query $Q$ with $\mathrm{hw}(Q) \le k$ and a
database $\mathrm{DB}$, with no decomposition supplied, computes the answer of $Q$ on $\mathrm{DB}$ in time
polynomial in the combined size of the input (the query and the database) and of the answer. Queries,
databases and answers are as on
[Answers of conjunctive queries with a supplied hypertree decomposition](answers-of-cqs-with-a-supplied-hypertree-decomposition.md):
the query is a rule whose argument lists consist of variables and constants, the database has a finite
universe $U$, and the answer collects the head tuples of the substitutions of the query's variables by
values of $U$ that map every body atom to a fact of the database.

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)
- [Answers of conjunctive queries with a supplied hypertree decomposition](answers-of-cqs-with-a-supplied-hypertree-decomposition.md)
  (the query class and the semantics)

## Proof depends on

- [Hypertree decompositions of bounded width are computable in polynomial time](computing-hypertree-decompositions-of-bounded-width.md)
- [Answers of conjunctive queries with a supplied hypertree decomposition](answers-of-cqs-with-a-supplied-hypertree-decomposition.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §5.2, Corollary 5.19.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §3.1, the paragraph after the normal
  form (for every fixed $k \ge 1$, the queries of hypertree width at most $k$ are answered in polynomial
  time, in input-output polynomial time for non-Boolean queries, by computing a decomposition and then
  evaluating with it).
