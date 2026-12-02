# Bayes Ball M

The instrumented Bayes-ball search: build the child table (one unit per node and per parent
entry), then run the worklist from the start visits `(j, fromChild)`, `j ∈ J`, with fuel
`|J| + 3|E| + 1`. Returns the visited states.
