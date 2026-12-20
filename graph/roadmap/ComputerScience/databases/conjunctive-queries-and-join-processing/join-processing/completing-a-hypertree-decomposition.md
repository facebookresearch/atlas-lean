# Completing a hypertree decomposition

Let $Q$ be a conjunctive query and $k \ge 1$. Every hypertree decomposition of $Q$ of width $k$ can be
turned into a complete hypertree decomposition of $Q$ of width $k$, as follows. For each atom
$A \in \mathrm{atoms}(Q)$ such that no vertex $q$ has both $\mathrm{var}(A) \subseteq \chi(q)$ and
$A \in \lambda(q)$, choose a vertex $p$ with $\mathrm{var}(A) \subseteq \chi(p)$, which exists by the
first condition of a hypertree decomposition, and attach to $p$ a new child $v_A$ with
$\lambda(v_A) = \{A\}$ and $\chi(v_A) = \mathrm{var}(A)$. The result is a complete hypertree decomposition
of $Q$, and its width is still $k$.

## Remarks

The source's claims beyond the statement above. The manuscript of Gottlob, Leone and Scarcello adds that
this transformation can be carried out in logarithmic space (Lemma 4.3). The manuscript is unrefereed,
and its published version was not read.

## Depends on

- [Hypertree decompositions and hypertree width](hypertree-decompositions-and-hypertree-width.md)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §4.1, Lemma 4.3 and its proof.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §3, the paragraph after Definition 3.1
  (a complete decomposition of the same width can be computed from any hypertree decomposition).
