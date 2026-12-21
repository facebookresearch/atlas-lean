# Answers of conjunctive queries with a supplied hypertree decomposition

Fix $k \ge 1$. A conjunctive query $Q$ is a rule

$$
\mathrm{ans}(\mathbf{u}) \leftarrow r_1(\mathbf{u}_1) \wedge \cdots \wedge r_n(\mathbf{u}_n)
$$

with $n \ge 0$, where $r_1, \ldots, r_n$ are relation names of the database schema (not necessarily
distinct), $\mathrm{ans}$ is a relation name outside it, and the argument lists
$\mathbf{u}, \mathbf{u}_1, \ldots, \mathbf{u}_n$ are lists of variables and constants of the right
lengths. Constants and repeated variables may occur in the body and in the head, and a list may be
empty. A database $\mathrm{DB}$ consists of a finite relation for each relation name of the schema and a
finite universe $U$ containing every value that occurs in $\mathrm{DB}$. The answer of $Q$ on
$\mathrm{DB}$ is the relation of all tuples $\mathbf{u}\theta$ for the substitutions
$\theta : \mathrm{var}(Q) \to U$ with $r_i(\mathbf{u}_i)\theta \in \mathrm{DB}$ for every
$i = 1, \ldots, n$, where $\mathbf{u}\theta$ replaces each variable $X$ of $\mathbf{u}$ by $\theta(X)$.

There is an algorithm that, given a database $\mathrm{DB}$, a conjunctive query $Q$ and a hypertree
decomposition of $Q$ of width at most $k$, computes the answer of $Q$ on $\mathrm{DB}$ in time polynomial
in the combined size of the input (the database, the query and the decomposition) and of the answer.

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md) (conjunctive
  queries and their answers; the semantics used here is the one stated above)

## Proof depends on

- [Completing a hypertree decomposition](completing-a-hypertree-decomposition.md)
- [An acyclic Boolean query from a hypertree decomposition](acyclic-boolean-query-from-a-hypertree-decomposition.md)
- [Yannakakis' algorithm for acyclic join queries](../yannakakis-algorithm-for-acyclic-join-queries.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §2.1 (conjunctive queries and their answers) and §4.2, Theorem 4.7.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §2 (conjunctive queries and their
  answers) and §3.1 (evaluation with a generalized hypertree decomposition of width at most $k$, in time
  polynomial in the combined size of the input and the output for non-Boolean queries).
