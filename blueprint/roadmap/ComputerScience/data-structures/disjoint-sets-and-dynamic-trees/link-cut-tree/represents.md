# Representation by ordered auxiliary trees

For a heap and a reference state over a monoid, the reference forest and its preferences must
be valid. The heap's cell count must equal the reference count, and a handle belongs to the
reference forest if and only if it is below that count. Every represented root has identity
weight. For each preferred path there must be an auxiliary tree whose inorder list equals the
path and which the heap stores with the reference weights and the specified up-pointer at its
root. In some represented tree, the first vertex of the path must be its root if that pointer
is absent, or a child of the pointed-to vertex if it is present. It is the partition of the
valid reference forest into preferred paths, together with the inorder equalities and handle
range, that gives disjoint coverage of the allocated handles, not the local storage equations
alone.
