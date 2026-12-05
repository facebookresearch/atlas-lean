# One costed step of a probabilistic program

For variables with decidable equality, step
from the current command `c`, state `σ`, and list `pending` of commands left to run in order. The
result is the immediate cost in units of time and a list of alternatives available to the demonic
scheduler. Each alternative is a probability distribution of total mass one over abort (`none`)
and normal successors (`some (σ', todo)`, with normal termination if `todo` is empty).

`empty` and `skip` continue unchanged at cost zero and one; `halt` aborts at cost zero.
Assignment samples in `σ` and updates only its target variable, at cost one. A sequence puts its
first and second command, in that order, before `pending` at cost zero. Choice has cost zero and
provides one point mass per operand (left before right, retained even for equal operands).
A conditional costs one and sends the guard mass at `true` and `false` to its then- and
else-branches, adding the masses if the successors coincide. A loop costs one and sends the
`true` mass to its body followed by the loop and the `false` mass directly to `pending`.
Neither guard changes the state.
