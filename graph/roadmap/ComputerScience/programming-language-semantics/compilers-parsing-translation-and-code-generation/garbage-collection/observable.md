# The observable heap

The observable heap of a heap graph `H` is the restriction of `H` to
its reachable cells. Its allocated addresses are the reachable addresses of `H`, it has a pointer
edge between two of them exactly when `H` does, and its roots are the roots of `H`, all of which
are reachable. Cells that are not reachable, and the pointers stored in them, are left out.
