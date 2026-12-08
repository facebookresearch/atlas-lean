# Quasireversible Markovian queue

A stationary Markovian queue is quasireversible if its current state is independent of both future arrivals and past departures, providing a local sufficient condition under which open networks of queues admit product-form stationary distributions.

Let $X = (X(t))_{t \in \mathbb{R}}$ be a stationary Markov process (on a countable or general state space $\mathcal{S}$, allowing supplementary continuous variables for general service distributions) modeling a queue serving a countable set $C$ of customer classes, where transitions corresponding to class-$c$ arrivals and class-$c$ departures are distinguished.

Following Kelly (Section 3.2), the queue $X$ is *quasireversible* if for every $t_0 \in \mathbb{R}$ the state $X(t_0)$ is stochastically independent of:

1. the arrival processes of all classes $c \in C$ after time $t_0$; and
2. the departure processes of all classes $c \in C$ prior to time $t_0$.

## Depends on

- [Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

None.

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979 (reprinted Cambridge University Press, 2011, ISBN 978-1-107-40115-0), [http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html](http://www.statslab.cam.ac.uk/~frank/BOOKS/kelly_book.html), Section 3.2, Definition of Quasireversibility.
- J. Walrand, *An Introduction to Queueing Networks*, Prentice-Hall, 1988, Chapter 3.
