# Context Pair HMM

A context-dependent pair HMM over the alphabet `α` with weights in `R` (Arribas-Gil and
Matias 2011, Section 2): the weights `start s` of the first state of the hidden path and
`trans s t` of a step from `s` to `t`, the weight `emitM a b` (the source's `h a b`) of a match
column `(a, b)` that is the first column or follows a gap column, the weight
`emitCtx a b c d` (the source's `h̃ (a, b | c, d)`) of a match column `(a, b)` that follows the
match column `(c, d)`, and the weights `emitX a` (`f a`) and `emitY b` (`g b`) of gap columns.
