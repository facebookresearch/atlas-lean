# Infinite and Zeno executions of a hybrid automaton

Let $H$ be a closed-invariant [hybrid automaton](hybrid-automata-and-their-executions.md). An *infinite execution* of $H$ from a state $p$ is a sequence of states $p = z_0, z_1, z_2, \dots$ in which, for every $i \ge 0$, a block leads from $z_i$ to $z_{i+1}$: an optional dwell from $z_i$ to a state $w_i$, followed by a jump from $w_i$ to $z_{i+1}$. The dwell is a time step of a duration $d_i \ge 0$, along which the state moves continuously in the location of $z_i$, or it is omitted, and then $w_i = z_i$ and $d_i = 0$.

Put $t_0 = 0$ and $t_{i+1} = t_i + d_i$. The dwell of block $i$ takes place during $[t_i, t_{i+1}]$, and its jump at the time $t_{i+1}$. The execution *occupies* at a time $t$ the states that its dwells pass at this time: for every $i$ with $t_i \le t \le t_{i+1}$ the state that the time step of block $i$ has reached after the time $t - t_i$, or $z_i$ if the dwell is omitted. At the time of a jump there can be several of them.

The *elapsed time* of the execution is $Z = \sum_{i \ge 0} d_i \in [0, \infty]$. The execution is *Zeno* if $Z < \infty$, that is, if it makes infinitely many jumps in finite time.

## Depends on

- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md), for time steps, jumps and blocks

## Expansion

A good expansion compares the definition with the one for [executions with half-open domains](executions-with-half-open-domains/a-dwell-time-bound-rules-out-zeno-executions.md), where the time intervals of the dwells form a hybrid time set.

## Sources

- J. Zhang, K. H. Johansson, J. Lygeros and S. Sastry, *Zeno hybrid systems*, International Journal of Robust and Nonlinear Control 11 (2001), <https://people.eecs.berkeley.edu/~sastry/pubs/OldSastryALL/ZhangZenoHybridSystems2001.pdf>, abstract and introduction (not read; unverified), for Zeno executions as executions with infinitely many discrete transitions in finite time.

Infinite executions of this model are defined here.
