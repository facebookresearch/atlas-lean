# Running the charged solver

`run cs` processes the constraints of `cs` in order from
`SolverState.init` with `process (fuel cs)`, charged as a `fold`. It starts from the
initialization charge `1 + v * v + 2 * t * v + v`, for the successor table, the solution and
pending-list tables, and variable headers for the input's indexed identifiers, where `t` and
`v` count the tokens and variables of `cs`. At the end it adds `v` plus the total length of
the solution lists of those variables (the final enumeration). The support sets specify
table dimensions; their mathematical construction by `toFinset` is not an executed
preprocessing algorithm.
