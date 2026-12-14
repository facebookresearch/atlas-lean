# Skew Exec

Totalized execution of a skew-heap history operation.
`skewExec .empty ss = .leaf` for every argument list `ss`;
`skewExec (.insert a) [t] = insert a t`;
`skewExec .delMin [t] = delMin t`; and
`skewExec .merge [t1, t2] = merge t1 t2`. Every other
operation/argument-list pair returns `.leaf`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, with the arity-mismatched cases totalized
as stated.)
