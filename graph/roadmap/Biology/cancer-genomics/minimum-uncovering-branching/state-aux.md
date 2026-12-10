# State Aux

`stateAux n v c` looks at the vertices `v, up(v), up(up(v)), …` in turn, at most `n` of
them, and returns the state `i` of the first one of the form `v(c,i)`, or `0` when it reaches
the root first or has looked at `n` vertices without finding one: `stateAux 0 v c = 0`,
`stateAux (n + 1) v(*,0) c = 0`, and `stateAux (n + 1) v(d,i) c` is `i` if `d = c` and
`stateAux n (up v(d,i)) c` otherwise.

## Sources

- arXiv:1604.02605, Supplementary Definition 9.
