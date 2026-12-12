# Root configurations are lower sets of non-root internal nodes

Let $t$ be the common
labeled topology of a species tree $S$ and a gene tree $G$. Sending a root configuration to the
set of non-root internal nodes of $G$ at or below its lineages is an order isomorphism from the
root configurations (`RootConfig t`), ordered by coalescence, onto the lattice of lower sets of the
non-root internal nodes of $G$ ordered by descent; its inverse sends a lower set $D$ to its cut
(`cutOf`), the lineages just below the root of $S$ when exactly the nodes of $D$ coalesce below
it. This holds for every $t$; it concerns the source's $C(S)$ when the root of $t$ is internal,
while for a single leaf both sides have one element, the empty configuration and the empty lower
set.
