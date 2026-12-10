# One step of the PC adjacency phase

For an ordered pair $(i,j)$ with current adjacency flag
$\mathrm{adj}(i,j)$ true, take the first size-$d$ candidate $S$ in the fixed order for which the
oracle declares $i$ and $j$ independent given $S$, in that query order. If there is such a
candidate, clear both adjacency flags and store $S$ at both $(i,j)$ and $(j,i)$, leaving all other
entries unchanged. If the flag is false or no candidate qualifies, return the original state.
