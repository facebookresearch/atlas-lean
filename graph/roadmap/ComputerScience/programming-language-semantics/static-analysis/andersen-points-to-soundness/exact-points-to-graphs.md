# Points-to graphs and exact memory states

For a pointer assignment problem with variables $X$, a *points-to graph* is a pair $G=(V,E)$ with $X \subseteq V$ and $E \subseteq V \times V$. Vertices stand for memory cells. A vertex that represents several concrete cells is a *summary location*.

An edge $(u,v) \in E$ records a possible pointer: a cell represented by $u$ may hold the address of a cell represented by $v$. In an *exact* graph each vertex represents a single cell, and the edges record its actual pointer contents in one memory state. Each vertex then has at most one outgoing edge, possibly none.

## Depends on

- [Flow-insensitive pointer assignment problems](flow-insensitive-pointer-assignments.md)

## Sources

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, §2, author copy, PDF p. 3 (vertices, edges, summary locations and exact graphs).
