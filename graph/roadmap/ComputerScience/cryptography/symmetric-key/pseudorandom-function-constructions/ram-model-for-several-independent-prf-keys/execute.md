# Execute

Execute at most `fuel` RAM steps. `none` records a timeout or an invalid instance index.
Halting consumes no step. Falling off the end of the finite program halts.
`evaluate` copies a key and input into a fresh oracle-free execution, then copies its output
back. Its cost is the callee's step count, in which nested `evaluate` calls count at their full
cost, plus `1 + b + 2 * k`.
