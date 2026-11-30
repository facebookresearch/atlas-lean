# Quasi-Monte Carlo integration

Quasi-Monte Carlo (QMC) rules estimate $\int_{[0,1]^d} f(x)\,dx$ by the equal-weight average $\frac1n \sum_{i=1}^n f(x_i)$ at deterministic points chosen to fill the cube evenly. The star discrepancy measures how evenly; the Koksma–Hlawka inequality turns small discrepancy into a deterministic error bound for integrands of bounded variation in the sense of Hardy and Krause; the Halton sequence is a classical low-discrepancy sequence. Compare plain Monte Carlo, whose root mean square error decays like $n^{-1/2}$.

- [Star discrepancy](star-discrepancy.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md)
- [Star discrepancy of the Halton sequence](halton-sequence-star-discrepancy.md)

## Related topics

- [Numerical quadrature](../numerical-quadrature/README.md): one-dimensional and product rules, which the curse of dimension makes ineffective for large $d$.
- [Monte Carlo and importance sampling](../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/README.md): the random-point counterpart, with an unbiased estimate and a probabilistic error.
- [Monte Carlo estimation and variance reduction](../../../ComputerScience/randomized-algorithms/monte-carlo-estimation/README.md): stratification and Latin hypercube sampling, which also spread points evenly but keep each point uniformly distributed.

## Sources

- A. B. Owen, *Practical Quasi-Monte Carlo Integration*, draft of January 2023, <https://artowen.su.domains/mc/practicalqmc.pdf>: Chapter 15, §§15.2–15.5.
