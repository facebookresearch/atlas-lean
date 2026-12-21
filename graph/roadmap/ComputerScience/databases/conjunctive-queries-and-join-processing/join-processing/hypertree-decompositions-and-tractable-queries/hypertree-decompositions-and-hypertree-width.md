# Hypertree decompositions and hypertree width

Let $Q$ be a conjunctive query, a rule

$$
\mathrm{ans}(\mathbf{u}) \leftarrow r_1(\mathbf{u}_1) \wedge \cdots \wedge r_n(\mathbf{u}_n)
$$

with $n \ge 0$ whose argument lists $\mathbf{u}, \mathbf{u}_1, \ldots, \mathbf{u}_n$ consist of variables and
constants. Write $\mathrm{atoms}(Q)$ for the set of atoms of its body and
$\mathrm{var}(Q)$ for the set of variables occurring in $Q$. For an atom $A$, $\mathrm{var}(A)$ is the
set of variables occurring in $A$, and for a set $R$ of atoms,
$\mathrm{var}(R) = \bigcup_{A \in R} \mathrm{var}(A)$.

A hypertree for $Q$ is a triple $\langle T, \chi, \lambda \rangle$ of a finite rooted tree $T$ and two
labelling functions that assign to each vertex $p$ of $T$ a set of variables
$\chi(p) \subseteq \mathrm{var}(Q)$ and a set of atoms $\lambda(p) \subseteq \mathrm{atoms}(Q)$. For a
vertex $p$, $T_p$ is the subtree of $T$ rooted at $p$ (the vertex $p$ and all its descendants), and
$\chi(T_p)$ is the union of the sets $\chi(v)$ over the vertices $v$ of $T_p$.

A hypertree decomposition of $Q$ is a hypertree $\langle T, \chi, \lambda \rangle$ for $Q$ that satisfies
the following four conditions.

1. For every atom $A \in \mathrm{atoms}(Q)$ there is a vertex $p$ with $\mathrm{var}(A) \subseteq \chi(p)$.
2. For every variable $Y \in \mathrm{var}(Q)$, the vertices $p$ with $Y \in \chi(p)$ induce a connected
   subtree of $T$ (the connectedness condition).
3. For every vertex $p$, $\chi(p) \subseteq \mathrm{var}(\lambda(p))$.
4. For every vertex $p$, $\mathrm{var}(\lambda(p)) \cap \chi(T_p) \subseteq \chi(p)$ (the special
   descendant condition).

A hypertree decomposition is complete if every atom $A \in \mathrm{atoms}(Q)$ has a vertex $p$ with
$\mathrm{var}(A) \subseteq \chi(p)$ and $A \in \lambda(p)$. The width of a hypertree decomposition is
the largest cardinality $\lvert \lambda(p) \rvert$ of a $\lambda$-label, and the hypertree width
$\mathrm{hw}(Q)$ of $Q$ is the least width of a hypertree decomposition of $Q$.

## Remarks

The source's claims beyond the statement above. The survey of Scarcello states the same definition for
a hypergraph, with $\lambda$-labels made of hyperedges: Conditions 1 to 3 define a
[generalized hypertree decomposition](../../tractable-conjunctive-queries/generalized-hypertree-decompositions-and-width.md),
and a hypertree decomposition is one that also satisfies Condition 4 (Scarcello, §3, Definition 3.1).

## Depends on

- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md) (conjunctive
  queries, their atoms and their variables)

## Sources

- G. Gottlob, N. Leone and F. Scarcello, *Hypertree decompositions and tractable queries*, Journal of
  Computer and System Sciences 64(3) (2002), 579–627, <https://doi.org/10.1006/jcss.2001.1809> (not read;
  unverified); read in the authors' manuscript arXiv:cs/9812022v1, <https://arxiv.org/abs/cs/9812022v1>,
  in the numbering of that version: §4.1, the definition of a hypertree for a query and Definition 4.1.
- F. Scarcello, *Query answering exploiting structural properties*, ACM SIGMOD Record 34(3) (2005), 91–99,
  <https://doi.org/10.1145/1084805.1084827>, read in the copy at
  <https://homepages.inf.ed.ac.uk/libkin/dbtheory/scarcello.pdf>: §3, Definition 3.1 and the paragraphs
  after it.
