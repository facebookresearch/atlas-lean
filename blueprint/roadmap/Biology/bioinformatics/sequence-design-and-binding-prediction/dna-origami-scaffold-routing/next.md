# Successor of an edge in the rotation at a vertex

For a plane instance, a vertex $v$ and an
edge index $k$, let $\rho$ be the rotation at $v$, of length $r$, and let $t$ be the position of $k$
in $\rho$, with $t = r$ when $k$ does not occur. The successor is the entry of $\rho$ at position
$(t + 1) \bmod r$, and $0$ when that position is out of range.

## Sources

- J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Section 5.
