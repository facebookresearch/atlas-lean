# The weight of a concatenation factorizes

For all lists of columns `A`, `B` and every
control state `p`, the weight of `A ++ B` read from `p` is the weight of `A` read from `p` times
the weight of `B` read from the control state `A.foldl toAutomaton.next p` reached after `A`
(the final weights are `1`).
