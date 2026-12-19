# Quasi-Monte Carlo integration

Quasi-Monte Carlo (QMC) rules estimate $\int_{[0,1]^d} f(x)\,dx$ by the equal-weight average $\frac1n \sum_{i=1}^n f(x_i)$ at deterministic points chosen to fill the cube evenly. The star discrepancy measures how evenly; the Koksma–Hlawka inequality turns small discrepancy into a deterministic error bound for integrands of bounded variation in the sense of Hardy and Krause; the Halton sequence in pairwise coprime bases is a classical low-discrepancy sequence. Compare plain Monte Carlo, whose root mean square error decays like $n^{-1/2}$.

- [Star discrepancy](star-discrepancy.md)
- [Vitali variation on a cube](vitali-variation.md)
- [Hardy–Krause variation anchored at one](hardy-krause-variation-at-one.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md)
- [Radical inverse in an integer base](radical-inverse.md)
- [Van der Corput sequence](van-der-corput-sequence.md)
- [Halton sequence](halton-sequence.md)
- [Radical inverse in a grid interval](radical-inverse-cell.md)
- [Consecutive Halton blocks in prime-base boxes](halton-consecutive-blocks.md)
- [When a Halton sequence is uniformly distributed](halton-uniform-distribution.md)
- [Niederreiter’s discrepancy bound and the van der Corput case](niederreiter-halton-bound.md)
- [Halton counts in boxes with grid endpoints](halton-grid-box-count.md)
- [Signed splitting of an anchored box](signed-box-splitting.md)
- [Weighted count of tuples of powers below a product bound](weighted-index-count.md)
- [Atanassov’s star discrepancy bound for Halton sequences](atanassov-halton-bound.md)
- [Riemann integrability under bounded Hardy–Krause variation](hardy-krause-riemann-integrable.md)
- [Integration error for the prime-base Halton rule](halton-integration-error.md)

## Related topics

- [Numerical quadrature](../numerical-quadrature/README.md): one-dimensional and product rules, which the curse of dimension makes ineffective for large $d$.
- [Monte Carlo and importance sampling](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/README.md): the random-point counterpart, with an unbiased estimate and a probabilistic error.
- [Monte Carlo estimation and variance reduction](../../../../ComputerScience/randomized-algorithms/monte-carlo-estimation/README.md): stratified sampling, which draws the points of each stratum from the conditional law on that stratum, and randomized Latin hypercube sampling, which places exactly one point in each of the $n$ equal intervals of every coordinate while keeping each point uniformly distributed on the cube.

## Sources

- H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, 1992: §§2.1–2.2 (discrepancy and Koksma–Hlawka) and §3.1 (Halton sequences) (not read; unverified).
- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §2.3, Example 2.4, and §3.5.
