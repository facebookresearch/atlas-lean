# Peers

Each peer `ℳ_i` is a finite automaton over the actions of peer
`i`: finitely many states (`finite`), an initial state (`init`), and a
transition relation (`step`). All states are accepting, so a word is accepted
exactly when a run over it exists (`PeerAccepts`).
