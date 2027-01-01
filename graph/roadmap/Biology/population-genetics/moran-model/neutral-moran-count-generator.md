# Mutant count generator on the Moran pair clock

For an integer $N\ge 1$, let $M_N$ be the one-step Moran transition matrix
at relative fitness $1$, and $R_N=N(M_N-I)$ the Moran rate matrix at that
fitness. Here $I$ is the identity matrix on $\{0,\ldots,N\}$.

Run the neutral replacements at Poisson rate $N^2/2$, including
self-replacements. From any initial count, the number $X^{(N)}_t$ of mutants
at time $t\ge 0$ is a continuous-time Markov chain with row generator

$$Q_N=\frac N2 R_N=\frac{N^2}{2}(M_N-I).$$

At each $0<x<N$ the entries in columns $x-1$ and $x+1$ of row $x$ are
both $x(N-x)/2$, the diagonal entry is $-x(N-x)$ and all other entries
vanish. Rows $0$ and $N$ are zero: both states absorb. For $N=1$ these
are the only rows.

## Depends on

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [One-step Moran probabilities](moran-prob.md)
- [Moran transition matrix](moran-matrix.md)
- [Moran rate matrix on the generation clock](../selection-migration-and-transmission/fitness-landscapes/moran-rate-matrix.md)
- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)

## Proof depends on

- [The Moran generator is a rate matrix](../selection-migration-and-transmission/fitness-landscapes/moran-rate-matrix-is-rate-matrix.md)
- [Uniformization with self-transitions](../../../Probability/markov-chains/construction-of-markov-chains/poissonized-markov-chain-semigroup.md)
- [One-step expectation under the Moran process](sum-moran-prob-mul.md)

## Sources

- R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, §1, (1.8), and §4, (4.2)–(4.3), with $u=e=\gamma=0$ and $\beta=N/2$.
- R. Gallager, [*Discrete Stochastic Processes*, MIT 6.262, Spring 2011, Chapter 6](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap06/), §6.4, pp. 279–280, through (6.35), with common event rate $N^2/2$.
