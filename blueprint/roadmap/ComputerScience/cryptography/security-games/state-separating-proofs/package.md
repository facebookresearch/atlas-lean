# Package

A package with state type `S`, exported interface `E` and imported interface `I`: an
initial distribution of its state, and, for every exported query `q` and state `s`, a
program that may call the oracles of `I` and draw random values and returns an answer to
`q` and the next state.
