# Relation-check budget of the tree-CSP algorithm

Under a root-first order, for `n`
variables with values in an inhabited type and domains of size at most `d`, the DAC pass and
greedy assignment together charge at most `n · d² + n · d` relation checks (a budget under the
declared charges, not an exact trace of calls).
