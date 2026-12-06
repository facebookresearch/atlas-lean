# Polymatrix Game

A graphical polymatrix game with self-loops: players `i : V` with `m i + 1` actions each
(actions are `Fin (m i + 1)`, with `0` the reference action), and a bimatrix game
`payoffs i j` for every ordered pair of players. The diagonal block `payoffs i i` is player
`i`'s self-loop game. A game on a directed graph is the special case with `payoffs i j = 0`
off-edge; only the diagonal blocks matter for volume conservation.
