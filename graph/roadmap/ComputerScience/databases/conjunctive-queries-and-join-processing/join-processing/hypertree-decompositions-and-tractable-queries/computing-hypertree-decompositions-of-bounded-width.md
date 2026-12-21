# Hypertree decompositions of bounded width are computable in polynomial time

Fix $k \ge 1$. There is an algorithm that, given a conjunctive query $Q$, decides whether
$\mathrm{hw}(Q) \le k$ and, when it is, outputs a hypertree decomposition of $Q$ in normal form of width at
most $k$, in time polynomial in the size of $Q$ (the degree of the polynomial may depend on $k$).

## Remarks

The source's claims beyond the statement above. The sources also bound the complexity of the
decision and the construction: deciding whether $\mathrm{hw}(Q) \le k$ is in LOGCFL, and a
decomposition of width at most $k$ is computed in the functional version of LOGCFL (Gottlob, Leone and
Scarcello, Theorems 5.15 and 5.17; Scarcello, §3). These bounds are collected on
[LOGCFL bounds for queries of bounded hypertree width](logcfl-bounds-for-bounded-hypertree-width.md).
The manuscript also gives a Datalog program, evaluable in polynomial time, that decides whether
$\mathrm{hw}(Q) \le k$ (§5.3). The manuscript is unrefereed, and its published version was not read.

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)
- [Hypertree decompositions in normal form](hypertree-decompositions-in-normal-form.md)

## Proof depends on

- [Every hypertree decomposition has a normal form of the same width](normal-form-of-a-hypertree-decomposition.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §5.2, Theorems 5.15 and 5.17 and the correspondence before Theorem
  5.17 between normal-form decompositions of width at most $k$ and accepting computation trees, and §5.3.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §3 (deciding hypertree width at most
  $k$ is tractable) and §3.1 (normal-form hypertree decompositions of width at most $k$ can be computed in
  time polynomial in the size of the hypergraph, exponential in $k$).
