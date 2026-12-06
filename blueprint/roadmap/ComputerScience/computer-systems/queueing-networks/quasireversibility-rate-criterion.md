# Rate criterion for quasireversibility

Let $X$ be a stationary Markov process on a countable state space $\mathcal{S}$, with stationary distribution $\pi$ and transition rates $q(x, y)$, modelling a queue that serves a countable set $C$ of customer classes, and for each class $c \in C$ and state $x$ let $A_c(x)$ be the set of states reached from $x$ by a class-$c$ arrival. Then $X$ is a [quasireversible queue](quasireversible-queue.md) if and only if, for every class $c \in C$, there is a constant $\alpha_c$ such that:

1. from every state $x \in \mathcal{S}$, the total class-$c$ arrival rate $\sum_{y \in A_c(x)} q(x, y)$ equals $\alpha_c$; and
2. from every state $x \in \mathcal{S}$, the total class-$c$ arrival rate of the time-reversed process, whose class-$c$ arrivals are the class-$c$ departures of $X$, equals $\alpha_c$.

In that case the class-$c$ arrival processes, $c \in C$, are independent Poisson processes of rates $\alpha_c$, and so are the class-$c$ departure processes.

## Proof sketch

A state-independent arrival rate makes the arrivals after $t_0$ a Poisson process independent of $X(t_0)$; applied to the time-reversed process, which is again a stationary Markov process, the second condition makes the departures before $t_0$ a Poisson process independent of $X(t_0)$. Conversely, independence of $X(t_0)$ from the next arrival forces the arrival rate to be the same in every state, forward and in reverse.

## Depends on

- [Quasireversible Markovian queue](quasireversible-queue.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

None.

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979 (reprinted Cambridge University Press, 2011, ISBN 978-1-107-40115-0), [http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html](http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html), Section 3.2 (the characterization of quasireversibility by the arrival rates of the process and of its time reversal).
