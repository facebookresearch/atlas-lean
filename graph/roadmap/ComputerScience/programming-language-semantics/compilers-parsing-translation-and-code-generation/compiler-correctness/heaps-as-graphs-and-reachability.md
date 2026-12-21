# Heap as a graph

An abstract heap over an address type consists of a finite set of allocated cells, a directed graph whose vertices are exactly those cells, and a set of root cells chosen among them. An edge from $u$ to $v$ means that cell $u$ stores a pointer to cell $v$; a cell may have any number of successors, including none, and may point to itself. Both the set of allocated cells and the set of roots may be empty.

## Remarks

Which cells are reachable from the roots, along any finite walk of pointer edges, is the subject of [the characterization of reachable cells](reachable-iff.md).

## Sources

- R. Jones, A. Hosking and E. Moss, *The Garbage Collection Handbook*, CRC Press, 2011
