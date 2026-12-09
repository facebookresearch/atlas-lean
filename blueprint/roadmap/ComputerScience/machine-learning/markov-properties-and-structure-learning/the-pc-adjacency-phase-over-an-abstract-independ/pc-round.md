# One round of the PC adjacency phase

Starting with the given estimate, apply the size-$d$
step in lexicographic order to every pair $(i,j)$ with $i\lt j$, passing each updated estimate to the
next step. Return the final estimate.
