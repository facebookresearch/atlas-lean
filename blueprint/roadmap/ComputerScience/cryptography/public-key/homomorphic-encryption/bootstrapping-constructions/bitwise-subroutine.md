# Bitwise Subroutine

A terminating subroutine in a fixed atomic state-transition model.
Inputs are loaded by `start`; `none` signals halting. Its cost is the number of
transitions until the first halted state, rather than a supplied runtime label.
