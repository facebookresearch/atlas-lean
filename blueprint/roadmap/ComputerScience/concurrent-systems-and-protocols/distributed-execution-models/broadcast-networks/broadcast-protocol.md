# Broadcast Protocol

A broadcast protocol `P = (Q, Σ, qin, T)`: a finite set `Q` of states, a
finite set `Msg` of messages, an initial state `qin`, and transitions
`trans ⊆ Q × Op_Σ × Q`. Finiteness of `Q` and `Msg` is required through
`Fintype` instances at use sites.
