# Critical position

**Critical position** (Knuth and Moore 1975, §6, p. 305). A position is critical when its
Dewey coordinates `a` (the moves from the root, numbered from `0`) have the move `0` at every odd
index, or the move `0` at every even index. Knuth and Moore number moves and coordinates from
`1`: their move `1` is `0` here, and their coordinate `aᵢ` is the entry at index `i - 1`. Their
definition, "`aᵢ = 1` for all even values of `i` or for all odd values of `i`", is symmetric in
the two parities, so the shift of the index does not change the set. Their examples `21412` and
`11` are the critical positions `[1, 0, 3, 0, 1]` and `[0, 0]` here, and their `12112` is
`[0, 1, 0, 0, 1]`, which is not critical.
