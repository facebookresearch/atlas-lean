# Unary Amortized

A unary amortized structure with operation type `Op` and state
type `State`, in a common universe. Its data are an initial state
`init`, a transition `nxt : Op → State → State`, an invariant
`inv`, and real-valued actual cost `T`, potential `Phi`, and bound
`U`. Its proof fields say that `init` satisfies the invariant,
every transition preserves it, `Phi` is nonnegative on invariant
states, `Phi init = 0`, and, for every invariant state `s` and
operation `f`, `T f s + Phi (nxt f s) - Phi s ≤ U f s`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, locale `Amortized`.)
