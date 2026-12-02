# Clean-ancilla ladder

**Clean-ancilla ladder** for at least two controls: `a` holds the AND of the controls
processed so far (at the start, the first control), `c :: cs` are the remaining controls, `t` is
the target and `ws` the unused ancillas. With no control after `c` it is the five-gate Toffoli
list from `a, c` to `t`. Otherwise a Toffoli list writes `a ∧ c` into the first ancilla `w`, the
ladder continues from `w`, and the same Toffoli list returns `w` to its value. It is meant for
`ws.length = cs.length`; any call, top-level or recursive, which still has a control after `c`
(the list `cs` is nonempty) but has no ancilla left (the list `ws` is empty) returns the empty
list; Toffoli pairs already emitted by outer calls remain, so the whole list need not be empty,
and one outer pair around an empty inner call still has ten gates. The AND, write and uncompute
reading assumes clean, distinct, in-range wires.
