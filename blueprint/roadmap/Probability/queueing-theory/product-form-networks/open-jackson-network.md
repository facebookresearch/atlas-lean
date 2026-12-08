# Open Jackson network with single servers

The network has $N\ge 1$ stations, indexed by $1,\ldots,N$. Each has one server, an unlimited waiting room and first-come, first-served discipline. External arrivals at station $i$ form a Poisson process of rate $\lambda_i\ge 0$, with the processes independent across stations. A service at station $i$ has the exponential law of rate $\mu_i>0$. Service times, including different visits of one customer, are mutually independent and independent of the external arrival processes.

After service at $i$, a customer immediately joins station $j$ with probability $p_{ij}\ge 0$, or exits with probability $p_{i0}=1-\sum_{j=1}^N p_{ij}\ge 0$. The choice is independent of the network's history given $i$. Use Kelly's convention of no immediate return to the same station: $p_{ii}=0$. Write $P=(p_{ij})_{1\le i,j\le N}$ for the internal routing matrix and $\lambda=(\lambda_1,\ldots,\lambda_N)$ for the row vector of external rates.

The open routing condition in this model has two parts. For every station, there is a positive-probability routing path to it from a station receiving external arrivals at a positive rate, possibly that station itself. From every station there is also a positive-probability path to exit, either directly or after other visits. Here a path uses finitely many routing choices and every choice it uses has positive probability.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Exponential law with positive rate](../../distributions/continuous/exponential-distribution/integral-id-exp-measure.md)

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's copy, §2.3, p. 40, and §2.4, pp. 48–49, 52 and 54](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch2.pdf): zero diagonal, reachability and exit conditions, FCFS discipline and single-server rates in the open migration model.
- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definitions 2.4–2.5, pp. 312–313: waiting rooms, independent service and interarrival times, and Markov routing.
