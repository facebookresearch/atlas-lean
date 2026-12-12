# Skew U

The totalized real-valued bound for a skew-heap history operation.
`skewU .empty ss = 1` for every argument list `ss`; insertion and
root deletion on `[t]` both get `3 * Real.logb 2 (size1 t + 2) + 2`;
merge on `[t1, t2]` gets
`3 * Real.logb 2 (size1 t1 + size1 t2) + 1`. Every other
operation/argument-list pair gets `0`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Skew_Heap_Analysis.thy`, with the arity-mismatched cases totalized
as stated.)
