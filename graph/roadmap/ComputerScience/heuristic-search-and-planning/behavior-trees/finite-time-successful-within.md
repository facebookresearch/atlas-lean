# Finite time success with a time bound

A behavior tree $T$ with time step $\Delta t > 0$ is
finite time successful with region of attraction $A$ and time bound $\tau \in \mathbb R$ if $T$
returns Running at every state in the set $A$ and, from every start $x \in A$, it returns Success
at the state after some number $k \ge 0$ of ticks with $k \, \Delta t \le \tau$, while the states
after $0, \dots, k - 1$ ticks are in $A$.

## Depends on

- [Behavior tree](behavior-tree.md)
- [Time step of a behavior tree](time-step.md)
- [Running, success and failure regions of a behavior tree](running-success-and-failure-regions.md)
- [State of a behavior tree after a number of ticks](state-after-a-number-of-ticks.md)

## Proof depends on

None; this is a definition.

## Sources

- M. Colledanchise and P. Ögren, *Behavior Trees in Robotics and AI: An Introduction*, CRC Press, 2018 (Definition 5.5, p. 66).
