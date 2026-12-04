# Walk between two nodes

`WalkFrom G u v s`: the edge list `s` is a walk from `u` to `v`,
that is, either `s` is empty and `u = v`, or the first edge of `s` leaves `u` and the rest of `s`
is a walk from its target to `v`.

## Sources

- M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to theory: safe, complete and linear-time*, arXiv:2002.10498v3, Section 3 (a walk goes from `t(W)` to `h(W)`, and every node has an empty walk).
