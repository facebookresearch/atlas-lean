# Bitwise Subroutine

A terminating subroutine in an atomic state-transition model: `start` loads an input into a
state, `step` makes one transition and returns `none` at a halted state, `output` reads the result
from a state, and `terminates` says that from every input some number of transitions reaches a
halted state.
