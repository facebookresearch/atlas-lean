# Positions examined by alpha-beta

`alphaBetaVisits p a b pos t` runs alpha-beta pruning
on the game tree `t` for player `p` with window `[a, b]`, with the control flow of
`alphaBeta p a b t`, where `pos` is the Dewey position of `t`. It returns the value `alphaBeta`
returns, together with the positions on which `alphaBeta` is called (Knuth and Moore's examined
positions, internal positions included) in call order: a leaf records its own position, and an
inner node records its own position followed by the positions examined by the scan of its
children. Child `i` of `pos` (numbered from `0`) is `pos ++ [i]`.
