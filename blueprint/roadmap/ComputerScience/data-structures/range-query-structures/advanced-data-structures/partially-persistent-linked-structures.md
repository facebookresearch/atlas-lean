# Partially persistent linked structures

A linked structure has nodes of fixed layout: each node has a fixed number of information fields and pointer fields. A pointer contains a node address or the null value. A fixed number of named entry pointers give access to the structure. An access step starts through an entry pointer or follows a pointer of a node already accessed in that operation. A primitive update creates a node, changes one field of an accessed node, or changes an entry pointer. Creation explicitly initializes the information fields, sets all pointer fields to null, and adds the node to the set of nodes accessed in the current operation. When writing a pointer, its target is null or a node already accessed in the operation.

Version $0$ is the empty structure, with null entry pointers. The $i$th update operation produces version $i$ from version $i-1$. A *partially persistent* representation permits an access operation to specify any existing version, without affecting it, but permits an update operation only on the newest version. Thus the previously published versions form a linear history: after publishing a new version, an access to an older version must still observe that version's entry pointers and node fields. Full persistence, in contrast, also permits updates to older versions.

## Sources

- J. R. Driscoll, N. Sarnak, D. D. Sleator and R. E. Tarjan, [Making Data Structures Persistent](https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf), *Journal of Computer and System Sciences* 38(1):86–124, 1989, §1, pp. 87–89.
