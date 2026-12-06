# The heap after reclaiming

For a heap graph `H` and a list `free` of cells of `H`, the
heap after reclaiming `free` is the restriction of `H` to the cells that are not on `free`. Its
allocated addresses are the addresses of those cells, it has a pointer edge between two of them
exactly when `H` does, and its roots are the roots of `H` among them.
