# Strategy

A strategy is a dependent function taking a legal history `h`, a proof that its current
state has owner `controller`, and a proof that `M.enabled h.current` is nonempty, and returning
an element of `M.enabled h.current`.
