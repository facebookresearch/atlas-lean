# Soundness of Andersen's analysis for labelled allocation sites

Fix an intraprocedural pointer assignment problem $(X,A)$ with variables $X$. The normalized assignments in $A$ have the forms $x := \&y$, $x := y$, $x := {*}y$, ${*}x := y$ and $x := \mathtt{malloc}_i()$, with $x,y \in X$. Each allocation site has its own label $i$, retained on every execution of that assignment.

The target concerns defined finite traces of assignments from $A$, starting with the exact graph $(X,\varnothing)$. Write $s(u)=v$ for an edge from $u$ to $v$ in the current graph. A missing outgoing edge makes the corresponding read undefined. Each step overwrites just the destination's outgoing edge, adding it if absent. All reads use the same pre-state, even when locations alias. If any required read is undefined, there is no step.

- Address taking, copying and loading set the target of $x$ to $y$, $s(y)$ and $s(s(y))$, respectively.
- A store ${*}x := y$ sets the target of $s(x)$ to $s(y)$.
- Allocation adds a fresh cell with no outgoing edge, records its site $i$ and makes $x$ point to it.

The abstraction $\alpha$ fixes each variable and sends every cell allocated at site $i$ to the same token $m_i$. These tokens are distinct from variables and from one another for different sites. Let $\mathrm{pt}$ be the least solution of Andersen's inclusion constraints for $A$, treating $x := \mathtt{malloc}_i()$ as $x := \&m_i$. There is one points-to set per abstract vertex, independent of program point or calling context.

The soundness target is the following invariant for every edge $u \to v$ in every graph reached by such a trace, including the initial graph:

$$\alpha(v) \in \mathrm{pt}(\alpha(u)).$$

It does not require every abstract edge to be realizable.

## Depends on

- [Transition systems for operational semantics](../../the-imp-language/operational-semantics-of-imp/transition-systems-for-operational-semantics.md)
- [Flow-insensitive pointer assignment problems](flow-insensitive-pointer-assignments.md)
- [Points-to graphs and exact memory states](exact-points-to-graphs.md)
- [Realizability in points-to graphs](points-to-realizability.md)
- [Andersen's inclusion constraints](../inclusion-and-unification-based-pointer-analysis/andersen-s-inclusion-constraints.md)

## Background

- [Monotone frameworks and the work-list algorithm](../monotone-frameworks-and-the-worklist-algorithm.md)

## Expansion

- Give the site-labelled step relation and the abstraction above as separate definitions with a settling source.
- The invariant is derived here, not taken from a source. A good expansion proves it in Lean by induction on the length of the trace, with one case for each of the five assignment forms, including a store whose locations alias and repeated allocation at one site.

## Sources

The sources below supply the definitions and conventions only. The invariant is derived here; no cited source proves it.

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, author copy, §2, PDF pp. 3–4 (exact graphs, the initial graph and traces in Definition 1, the four rules and the translation of an allocation), §3.1, PDF pp. 5–6 (simultaneous premises), and §§3.1–3.2, PDF p. 8 (calling contexts and allocation sites).
- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/CU-CS-1083-11-ptaprecision.pdf), University of Colorado Boulder technical report CU-CS-1083-11, 2011, Appendix A.1, Definitions 3–4, p. 23 (PDF p. 25) (the concrete steps, including missing edges and fresh cells).
- A. A. Mathiasen and A. Pavlogiannis, [*The Fine-Grained and Parallel Complexity of Andersen's Pointer Analysis*](https://arxiv.org/pdf/2006.01491v3), arXiv:2006.01491v3, §2.1, Table 1 and p. 1:5 (the four constraints and their least solution). Published in *Proceedings of the ACM on Programming Languages* 5, POPL, 2021, [doi:10.1145/3434315](https://doi.org/10.1145/3434315) (not read; unverified).
- Background on the analysis: A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/), Aarhus University lecture notes, 2022 (not read; unverified).
- Original attribution: L. O. Andersen, *Program Analysis and Specialization for the C Programming Language*, PhD thesis, University of Copenhagen, 1994 (not read; unverified).
