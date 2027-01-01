# Supergraphs

Let $G$ give a type of procedures with a designated main procedure. For each procedure $p$, the data give types of ordinary nodes and of local call identifiers, a callee for each call, and an ordinary control-flow relation between nodes of $p$. The node set $N^*$ of the supergraph $G^*=(N^*,E^*)$ consists of pairs of a procedure and one of its nodes: its unique start $s_p$, its unique exit $e_p$, an ordinary node, or one of the two distinct nodes for a call (the call node $c$ and its return-site node $r$).

The edges $E^*$ between two supergraph nodes are of four kinds:

- an ordinary flow edge within a procedure, when its control-flow relation contains the ordered pair;
- a call-to-return-site edge from $c$ to $r$ within the caller;
- a call-to-start edge from $c$ to the start of its callee;
- an exit-to-return-site edge from the exit of that callee to $r$.

The last three edges are contributed by each call. Edge kinds are distinct even if their endpoints coincide, and the callee may be the caller itself.

For paths in this graph, see [valid paths and IVP](valid-paths-and-ivp.md), [same-level valid paths](same-level-valid-paths.md), and [call-stack discipline from main](call-stack-discipline-from-main.md).

## Sources

- T. Reps, S. Horwitz and M. Sagiv, "Precise interprocedural dataflow analysis via graph reachability", *Conference Record of the 22nd ACM Symposium on Principles of Programming Languages (POPL 1995)*, <https://research.cs.wisc.edu/wpis/papers/popl95.pdf>: Section 2, Definitions 2.1 (supergraph), 2.2 (paths) and 2.3 (same-level valid and valid paths).
- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 8.1 (interprocedural control flow graphs).
