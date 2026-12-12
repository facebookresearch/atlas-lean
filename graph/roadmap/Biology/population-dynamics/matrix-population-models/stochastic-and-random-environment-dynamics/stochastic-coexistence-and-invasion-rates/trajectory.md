# Trajectory

The process started at `z`, driven by an environmental sequence `ξ`, with fitnesses `F` and
auxiliary map `G`: its state is `z` at time $0$, and, for every time `t`, its state at time $t + 1$
is $\mathrm{update}\ F\ G$ applied to its state at time `t` and to $\xi\ t$.
