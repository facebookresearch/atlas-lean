# Candidate conditioning sets from one side

In the PC algorithm, the candidate conditioning
sets of size $d$ for testing nodes $i$ and $j$ from the side of node $u$ are listed as follows. List
in increasing index order the nodes $k$ other than $i$ and $j$ for which the current adjacency flag
from $u$ to $k$ is true. Apply `List.sublistsLen d` to this list, then convert each resulting
sublist to a set without changing the order of the list of candidates.
