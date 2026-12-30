# First-step equations for the two-locus product moment of a pair

For two sequences at loci $A$ and $B$, let $\rho \ge 0$ and start the continuous-time chain with [rate matrix](../two-locus-rate.md) $Q_\rho$ in any of its [six states](../two-locus-state.md) $x$. Each pair of ancestral lineages merges at rate $1$ and each lineage carrying both loci recombines at rate $\rho/2$.

For $D \in \{A,B\}$ let $T_D$ be the first time $t \ge 0$ at which locus $D$ has coalesced, with $\inf\varnothing = \infty$. Write $u_x = \mathbb E_x[T_A T_B]$ and denote the linked, partly split and split states by $L,P,S$, respectively.

All six product moments are finite. If either locus has already coalesced in $x$, then $u_x = 0$. The other three expectations satisfy

$$\begin{aligned}
u_L &= \frac{2+\rho u_P}{1+\rho}, \\
u_P &= \frac{2+u_L+(\rho/2)u_S}{3+\rho/2}, \\
u_S &= \frac{1}{3}+\frac{2}{3}u_P.
\end{aligned}$$

## Depends on

- [States of the two-locus ancestral process](../two-locus-state.md)
- [Rate matrix of the two-locus coalescent](../two-locus-rate.md)
- [The two-locus coalescent rate matrix is a rate matrix](../is-rate-matrix-two-locus-rate.md)
- [Coalescence indicator at locus A](../coalesced-a.md)
- [Coalescence indicator at locus B](../coalesced-b.md)
- [Law of the driving step sequence of a Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [The explicit two-locus moments solve the moment equations](../product-moment-solution.md)
- [Backward equations for the mean hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time-backward.md)
- [Mean coalescence time at locus A](../eq-one-of-mean-time-a.md)
- [Mean coalescence time at locus B](../eq-one-of-mean-time-b.md)
- [Product moment of two hitting times, first-step equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/lintegral-ctmc-hitting-time-mul.md)
- [Product moment of hitting times from inside their union is zero](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/lintegral-ctmc-hitting-time-mul-of-mem.md)
- [Product moment of the two coalescence times, path form](../lintegral-coalescence-time-a-mul-coalesc.md)

## Sources

- R. Durrett, [*Probability Models for DNA Sequence Evolution*](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), 2nd ed., Springer, 2008, §3.1.1, pp. 84–87, Theorem 3.1 and its proof (the equations for $u$ immediately before the covariance recursion (3.2) on p. 86). The rate table on p. 85 groups the states with just one coalesced locus together.
