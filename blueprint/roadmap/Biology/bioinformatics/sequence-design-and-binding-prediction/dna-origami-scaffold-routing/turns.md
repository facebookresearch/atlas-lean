# Turns of an indexed walk

Let $p$ be an indexed walk with edge list $e_1, \dots, e_m$ and
vertex list $v_0, v_1, \dots, v_m$. The turns of $p$ are the $m$ pairs $(v_i, \{e_i, e_{i+1}\})$ for
$i = 1, \dots, m$, in this order, where $e_{m+1} = e_1$. For a closed walk these are the pairs of
consecutive edges together with the vertex where they meet, read cyclically: the last turn joins
$e_m$ to $e_1$ at $v_m = v_0$. The empty walk has no turns.

## Sources

- J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 2.
