# Arity Op

The number of argument states of an operation, defined by
`arityOp .Empty = 0`, `arityOp (.Insert x) = 1` for every `x`,
`arityOp .DelMin = 1`, and `arityOp .Merge = 2`.
(`Priority_Queue_ops_merge.thy`, Archive of Formal Proofs entry
`Amortized Complexity`, `arity`.)
