# Traffic equations for an open Jackson network

For an open Jackson network with external arrival rates $\lambda$ and internal routing matrix $P$, the traffic equations for a real row vector $\Lambda$ of total arrival rates are

$$
\Lambda_i=\lambda_i+\sum_{j=1}^N \Lambda_j p_{ji}\qquad (1\le i\le N).
$$

The equations express the balance of traffic at each station in equilibrium: the left side counts all arrivals, and the right side separates arrivals from outside and those routed from other stations. In row-vector notation they are $\Lambda=\lambda+\Lambda P$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5, p. 313, and Theorem 2.6, p. 314, equation (2): the traffic equations with the sum over all stations, including $j=i$.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology lecture notes (January 5, 2017), §§7.2 and 7.5, equation (7.10), for the same row-vector notation.
