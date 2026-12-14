# An indexed line-digraph root

The root arcs are indexed by the input vertices;
`G.label` is unrestricted. An arc of the input occurs exactly when the target of its first arc
is the source of its second arc.
Auxiliary edge data on the root are ignored; distinct arc identities are retained.
Parallel edges and loops in the root are allowed; a loop in the input detects a loop in the root.

## Sources

- Bagga and Beineke, [*A survey of line digraphs and generalizations*, §1, p. 69](https://www.dmlett.com/archive/v6/DML21_v6_pp68-83.pdf#page=2), for the head-to-tail adjacency convention.
