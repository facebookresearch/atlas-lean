# Every hypertree decomposition has a normal form of the same width

Let $Q$ be a conjunctive query and $k \ge 0$ an integer. If $Q$ has a hypertree decomposition of width $k$, then $Q$
has a hypertree decomposition of width $k$ in normal form. Hence $Q$ has a hypertree decomposition of
width $k$ if and only if it has one in normal form of width $k$.

## Remarks

The source's claims beyond the statement above. The manuscript of Gottlob, Leone and Scarcello bounds the
number of vertices of a normal-form hypertree decomposition of $Q$ by $\lvert \mathrm{var}(Q) \rvert$
(Lemma 5.7). Its proof uses, at the root as at every other vertex, that the $\chi$-label meets the set
of variables the proof assigns to that vertex; the root is assigned all of $\mathrm{var}(Q)$, so there
this means that the root's $\chi$-label is nonempty. Scarcello's survey repeats the bound for the normal
form it describes (Scarcello, §3.1). The manuscript is unrefereed, and its published version was not read.

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)
- [Hypertree decompositions in normal form](hypertree-decompositions-in-normal-form.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §5.1, Theorem 5.4 and its proof, and Lemma 5.7 with its proof.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §3.1, the paragraph on the normal form
  (a hypergraph has a hypertree decomposition of width $w$ if and only if it has one in normal form of the
  same width $w$).
