# Optimum of a CNF formula

The optimum of a formula `φ` over `n`
variables is the maximum, over all assignments `σ : Fin n → Bool`, of the
number of clauses of `φ` satisfied by the bitstring `List.ofFn σ`.
