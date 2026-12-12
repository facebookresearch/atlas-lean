# Without context the model is a classical pair HMM

If `emitCtx a b c d = emitM a b` for
all letters `a`, `b`, `c`, `d`, then `likelihood xs ys` is the total weight
`toPairHMM.likelihood xs ys` of the classical pair HMM `toPairHMM`, for all sequences.
