# Unique traffic solution for an open Jackson network

For an open Jackson network, the traffic equations have exactly one solution $\Lambda$ among real row vectors of length $N$. Every coordinate of this solution is strictly positive. With $I$ the $N\times N$ identity, the solution is

$$
\Lambda=\lambda(I-P)^{-1}=\lambda\sum_{k=0}^\infty P^k,
$$

where the matrix series converges entrywise and starts with $P^0=I$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md): the routing hypotheses, including reachability from outside and a path from each station to exit.
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Fundamental matrix of a transient block](../../../Biology/population-dynamics/life-tables/markov-chain-life-cycle-models/fundamental-matrix.md): the inverse $\left(I-P\right)^{-1}$ in this formula.

## Proof depends on

- [Stationary law from a return cycle](../../markov-chains/convergence-theorem-for-finite-markov-chains/stationary-law-from-a-return-cycle.md): finite irreducible routing with the exterior as a return state, as in Kelly's Exercise 2.4.1.

## Expansion

Link the finite absorbing-chain potential-matrix identity for the routing chain killed at exit. Record how the two routings used in the sources differ: the return-cycle calculation restarts at the exterior, whereas the Neumann-series calculation makes the exterior absorbing.

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's copy, §2.4, pp. 49 and 55, equation (2.9) and Exercise 2.4.1](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch2.pdf): uniqueness and positivity under the open routing conditions.
- L. Breuer and D. Baum, [*An Introduction to Queueing Theory and Matrix-Analytic Methods*](https://doi.org/10.1007/1-4020-3631-0_5), Springer (2005), Chapter 5, §2, pp. 81–82, equation (5.10) and the proof of Lemma 5.11: the traffic equations and the inverse as the Neumann series for the transient routing block.
- C. M. Grinstead and J. L. Snell, [*Introduction to Probability*](https://archive.org/stream/ost-math-amsbookmac/amsbook.mac_djvu.txt), §11.2, Theorems 11.3–11.4, pp. 417–418: almost-sure absorption when the finite routing chain can reach its absorbing state from every station, and the fundamental matrix of that chain.
