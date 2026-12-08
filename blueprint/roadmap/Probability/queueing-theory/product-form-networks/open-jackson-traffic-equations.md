# Traffic equations for an open Jackson network

For an open Jackson network with external arrival rates $\lambda$ and internal routing matrix $P$, the traffic equations for a real row vector $\Lambda$ of total arrival rates are

$$
\Lambda_i=\lambda_i+\sum_{j=1}^N \Lambda_j p_{ji}\qquad (1\le i\le N).
$$

The equations express the balance of traffic at each station in equilibrium: the left side counts all arrivals, and the right side separates arrivals from outside and those routed from other stations. In row-vector notation they are $\Lambda=\lambda+\Lambda P$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's copy, §2.4, pp. 49 and 55, equation (2.9) and Exercise 2.4.1](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch2.pdf): traffic equations in the scaling in which the routing coefficients in each row, including exit, sum to one, and the interpretation of total arrival rates.
- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Theorem 2.6, p. 314, equation (2).
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology lecture notes (January 5, 2017), §§7.2 and 7.5, equation (7.10), for the same row-vector notation.
