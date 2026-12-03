# Multiply-controlled NOT on basis indices:

When every qubit in `ctrls` reads `1`, apply
the bit flip at `t`; when some control does not read `1`, the index is left unchanged. That flip
changes bit `t` when `t < N` and is the identity when `t` is at or beyond `N` (for example at
`N = 1`, no controls, `t = 1`, state `0`, it does not flip). With no controls the condition is
vacuous, so it applies that flip. For `t` outside `ctrls` it is an involution
(`mcnotIndex_mcnotIndex`), hence a permutation of basis indices.
