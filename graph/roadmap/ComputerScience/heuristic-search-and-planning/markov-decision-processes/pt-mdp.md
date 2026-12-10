# The PT87 MDP of a circuit

**The PT87 MDP of a circuit** (PT87, p. 445), in reward form (reward = - cost). The states are
the gates of `C` and the sink `none`. An input gate `var i` earns `-1` if `x i` is false and `0`
otherwise, and moves to the sink. An or gate earns `0` and moves to its first reference under
action `false` and to its second under action `true`. An and gate earns `0` and moves to each of
its two references with probability `1/2`. The sink is absorbing with reward `0`. Constant, not
and mod gates (excluded by `IsMonotoneCircuit`) behave like the sink.
