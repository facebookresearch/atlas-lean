# Soundness of Andersen's analysis for labelled allocation sites

Consider a program whose normalized pointer operations are $x := \&y$, $x := y$, $x := {*}y$, ${*}x := y$ and allocations $x := \mathtt{malloc}()$, where $x$ and $y$ are variables. The intended analysis uses the least solution of Andersen's inclusion constraints, with one summary vertex per allocation site: it treats an allocation $x := \mathtt{malloc}()$ at site $i$ as $x := \&m_i$, where the summary vertex $m_i$, the abstract cell of site $i$ in those constraints, stands for every cell allocated at site $i$. It is flow-insensitive and context-insensitive: there is one points-to set per vertex, independent of program point and calling context.

The target theorem is coverage of every realizable pointer by these sets. In particular, if a variable or heap cell $u$ holds the address of a cell allocated at site $i$ in any reachable state, the points-to set of the vertex representing $u$ must contain the summary vertex for $i$.

## Depends on

- [Transition systems for operational semantics](../operational-semantics-of-imp/transition-systems-for-operational-semantics.md)
- [Flow-insensitive pointer assignment problems](flow-insensitive-pointer-assignments.md)
- [Points-to graphs and exact memory states](exact-points-to-graphs.md)
- [Realizability in points-to graphs](points-to-realizability.md)
- [Andersen's inclusion constraints](inclusion-and-unification-based-pointer-analysis/andersen-s-inclusion-constraints.md)

## Background

- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)

## Expansion

- Specify the concrete steps for the normalized operations, including fresh allocation, initialization and the treatment of undefined reads.
- State the soundness theorem for those steps and the least solution, with a source proving coverage for both variables and heap cells.

## Sources

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, author copy, §2, PDF pp. 3–4 (Definition 1, the four rules and the translation of an allocation), and §§3.1–3.2, PDF p. 8 (calling contexts and allocation sites).
- A. A. Mathiasen and A. Pavlogiannis, [*The Fine-Grained and Parallel Complexity of Andersen's Pointer Analysis*](https://arxiv.org/pdf/2006.01491v3), arXiv:2006.01491v3, §2.1, Table 1 and p. 1:5 (the four constraints and their least solution, not the concrete heap semantics). Published in *Proceedings of the ACM on Programming Languages* 5, POPL, 2021, [doi:10.1145/3434315](https://doi.org/10.1145/3434315) (not read; unverified).
- Background on the analysis: A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/), Aarhus University lecture notes, 2022 (not read; unverified).
- Original attribution: L. O. Andersen, *Program Analysis and Specialization for the C Programming Language*, PhD thesis, University of Copenhagen, 1994 (not read; unverified).
