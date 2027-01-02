# Quasi-Monte Carlo integration

Quasi-Monte Carlo (QMC) rules estimate $\int_{[0,1]^d} f(x)\,dx$ by the equal-weight average $\frac1n \sum_{i=1}^n f(x_i)$ at deterministic points chosen to fill the cube evenly. The star discrepancy measures how evenly; the Koksma–Hlawka inequality turns small discrepancy into a deterministic error bound for integrands of bounded variation in the sense of Hardy and Krause; the Halton sequence is a classical low-discrepancy sequence. Compare plain Monte Carlo, whose root mean square error decays like $n^{-1/2}$.

- [Star discrepancy](star-discrepancy.md)
- [Koksma–Hlawka inequality](koksma-hlawka-inequality.md)

## Halton sequence

- [Radical inverse and the van der Corput sequence](radical-inverse-and-van-der-corput-sequence.md)
- [Halton sequence](halton-sequence.md)
- [Star discrepancy of the Halton sequence](halton-sequence-star-discrepancy.md)
- [One-dimensional quadrature error identity](one-dimensional-qmc-error-identity.md)
- [Integral representation anchored at the upper corner](anchored-integral-representation.md)
- [Hlawka–Zaremba identity](hlawka-zaremba-identity.md)
- [Absolute box increment as a mixed-derivative integral](box-increment-mixed-derivative.md)
- [Star discrepancy of the van der Corput sequence](van-der-corput-sequence-star-discrepancy.md)
- [Compatible digit cells for Halton sequences with arbitrary bases](compatible-digit-cells-for-halton-sequences-with-arbitrary-bases.md)
- [The limiting Halton law and its singularity for shared factors](the-limiting-halton-law-and-its-singularity-for-shared-factors.md)
- [Integration error of the Halton sequence](halton-integration-error.md)

The discrepancy bound rests on these lemmas:

- [Consecutive Halton points fill elementary boxes evenly](consecutive-halton-points-in-elementary-boxes.md)
- [Counting Halton points in boxes aligned with the bases](halton-points-in-boxes-with-rational-corners.md)
- [Signed splitting of an anchored box](signed-splitting-of-an-anchored-box.md)
- [Nearest truncations in base b have digits of size at most b/2](nearest-truncations-give-signed-digits.md)
- [Counting products of powers below a bound](counting-products-of-powers.md)
- [A weighted sum over products of powers below a bound](weighted-sum-over-products-of-powers.md)

## Related topics

- [Numerical quadrature](../numerical-quadrature/README.md): one-dimensional and product rules, which the curse of dimension makes ineffective for large $d$.
- [Monte Carlo and importance sampling](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/monte-carlo-and-importance-sampling/README.md): the random-point counterpart, with an unbiased estimate and a probabilistic error.
- [Monte Carlo estimation and variance reduction](../../../../ComputerScience/randomized-algorithms/monte-carlo-estimation/README.md): stratified sampling, which draws the points of each stratum from the conditional law on that stratum, and randomized Latin hypercube sampling, which places exactly one point in each of the $n$ equal intervals of every coordinate while keeping each point uniformly distributed on the cube.

## Sources

- H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, 1992: §§2.1–2.2 (discrepancy and Koksma–Hlawka) and §3.1 (Halton sequences).
- J. Dick, F. Y. Kuo and I. H. Sloan, High-dimensional integration: the quasi-Monte Carlo way, *Acta Numerica* 22 (2013), 133–288, author copy <https://web.maths.unsw.edu.au/~z2265001/preprints/DKS2013_Acta_Num_Version.pdf>: §2.3, Example 2.4, and §3.5.
