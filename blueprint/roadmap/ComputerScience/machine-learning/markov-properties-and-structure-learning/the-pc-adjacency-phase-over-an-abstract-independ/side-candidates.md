# Candidate conditioning sets from one side

In the PC algorithm, the candidate conditioning
sets of size $d$ for testing nodes $i$ and $j$ from the side of node $u$ are listed as follows. List
in increasing index order the nodes k for which the current adjacency flag from u to k is true,
omitting i and j. Enumerate the d-element subsets recursively, taking those omitting the first
remaining node before those containing it.
