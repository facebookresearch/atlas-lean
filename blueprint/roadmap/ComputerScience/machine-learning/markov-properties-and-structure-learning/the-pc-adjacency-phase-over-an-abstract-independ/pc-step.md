# One step of the PC adjacency phase

For the ordered pair (i,j), if the current adjacency
flag at (i,j) is true and a size-d candidate separates the ordered query, clear both adjacency flags
and store the first such candidate in the fixed candidate order at both (i,j) and (j,i). Leave all
other entries unchanged. If either test fails, return the original state.
