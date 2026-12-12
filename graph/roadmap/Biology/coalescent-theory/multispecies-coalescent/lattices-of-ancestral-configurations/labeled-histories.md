# Labeled histories

Let $t$ be a planar rooted binary tree. A labeled history of $t$ is a
linear ordering of its internal nodes compatible with ancestry: a list of the internal nodes of
$t$ in which every internal node occurs exactly once and no node occurs before one of its proper
descendants (if $u$ comes before $v$, then $v$ is not a proper descendant of $u$). The list
records the order of the coalescences forward from the leaves: if $t$ has an internal root, that
root comes last; for a single leaf the history is empty. These lists are the linear extensions
(`linearExtensionLists`) of the internal nodes ordered by descent (`PlaneTree.InternalNode`).
