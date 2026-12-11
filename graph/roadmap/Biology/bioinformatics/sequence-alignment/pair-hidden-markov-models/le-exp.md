# Le Exp

The model `h'` is within the factor `exp ηs` of `h` from above on the start weights, and
within the factor `exp η` from above on the transition and emission weights:
`h'.start s ≤ exp ηs * h.start s`, `h'.trans s t ≤ exp η * h.trans s t`, and likewise for
`emitM`, `emitCtx`, `emitX` and `emitY`.
