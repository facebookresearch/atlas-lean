# Realizability in points-to graphs

Fix a pointer assignment problem $(X,A)$ and its labelled transition system on exact points-to graphs. A step $G \xrightarrow{a} G'$ means that executing assignment $a \in A$ in the state $G$ yields $G'$. The step relation is an input to the definition.

An exact graph $G$ is *realizable* if there is a finite sequence of steps

$$(X,\varnothing) = G_0 \xrightarrow{a_1} G_1 \xrightarrow{a_2} \cdots \xrightarrow{a_n} G_n = G.$$

The sequence of length zero gives the initial graph. An edge is *realizable* if it occurs in some realizable graph. A set of edges is *simultaneously realizable* if a single realizable graph contains them all.

## Depends on

- [Flow-insensitive pointer assignment problems](flow-insensitive-pointer-assignments.md)
- [Points-to graphs and exact memory states](exact-points-to-graphs.md)
- [Transition systems for operational semantics](../../the-imp-language/operational-semantics-of-imp/transition-systems-for-operational-semantics.md)

## Sources

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, §2, author copy, PDF pp. 3–4 (assignment steps and Definition 1).
