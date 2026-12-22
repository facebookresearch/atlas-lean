# Termination and moments of the finite-state roulette visit sum

For the rendering context, see [The rendering equation as a fixed-point equation](../the-rendering-equation-as-a-fixed-point-equation.md).
Here $S$ is a finite state set, $i\in S$ the start, $T$ a nonnegative real matrix
on $S\times S$ and $E\in\mathbb{R}^S$ an arbitrary real emission vector. Let $P$
be a nonnegative matrix on $S\times S$ with each row summing to $1$ and
$P_{xy}>0$ whenever $T_{xy}>0$. Fix $0<q_x<1$ for each state $x$.

At each visit to $x$, given the path so far, stop with probability $q_x$ and
survive with probability $1-q_x$. On survival choose $y$ with probability $P_{xy}$,
so the probability of making the move to $y$ is $Q_{xy}=(1-q_x)P_{xy}$.
Write $\Pr_i$ and $\mathbb{E}_i$ for probability and expectation from $i$.
For a completed path of positive probability $x_0=i,\ldots,x_N$, where $N$ counts moves, set

$$
W_0=1,\qquad W_{k+1}=W_k\frac{T_{x_k x_{k+1}}}{Q_{x_k x_{k+1}}}\quad(0\le k<N),
\qquad Z=\sum_{k=0}^N W_k E_{x_k}.
$$

Only moves with positive $Q_{xy}$ can occur. The score counts every visit,
including repeated visits and the stopping state. Write $\rho$ for the maximum
modulus of the complex eigenvalues of a matrix.

## Depends on

- [Stochastic matrix](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Continuation kernel of a stopped Markov chain](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/step-kernel.md)
- [Law of completed paths from a start state](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Unbiased estimator](../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/is-unbiased.md)

## Proof depends on

- [Survival mass of paths of length n](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/survival-mass.md)
- [Tail mass of the completed-path law](../../../../Probability/laws-of-large-numbers/roulette-path-law/tail-mass-of-completed-paths.md)
- [Geometric bound on survival mass](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/geometric-bound-on-survival-mass.md)
- [A Russian-roulette step preserves the mean](roulette-step-preserves-mean.md)
- [Unbiasedness of the visit-sum random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$](visit-sum-estimator-of-inverse-matrix-entries.md)
- [Neumann series under a spectral radius below one](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Expansion

- Establish almost sure termination and $\Pr_i(N\ge n)\le(1-\min_{x\in S}q_x)^n$ for all integers $n\ge0$ from the two path-mass results.
- For $\rho(T)<1$, establish $\mathbb{E}_i|Z|<\infty$ and unbiasedness for the solution of $I=E+TI$, namely $\mathbb{E}_i Z=I_i=\sum_{k\ge0}(T^kE)_i$, allowing signed $E$ rather than only a single nonzero unit entry.
- Under the additional hypothesis $\rho(K)<1$, where $K_{xy}=T_{xy}^2/Q_{xy}$ for $Q_{xy}>0$ and $K_{xy}=0$ otherwise, establish finite variance $\mathbb{E}_i[(Z-\mathbb{E}_i Z)^2]<\infty$ for the visit sum, not a payment at the stopping state alone.
- Check the two one-state obstructions with $E=P=1$: divergence of the target for $T=1$, $q=1/2$, and divergence of the second moment despite a finite target for $T=1/2$, $q=4/5$.

## Sources

- For the distinction between one decision and repeated path termination: M. Pharr, W. Jakob and G. Humphreys, *Physically Based Rendering: From Theory to Implementation*, 4th ed., MIT Press, 2023, online edition, [§2.2.4](https://pbr-book.org/4ed/Monte_Carlo_Integration/Improving_Efficiency) and [§13.2.1](https://pbr-book.org/4ed/Light_Transport_I_Surface_Reflection/Path_Tracing).
- For continuation probabilities and particle weights: E. Veach, [*Robust Monte Carlo Methods for Light Transport Simulation*](https://graphics.stanford.edu/papers/veach_thesis/thesis.pdf), Stanford University PhD thesis, 1997, §2.7.2, pp. 67–69, and Appendix 4.A, pp. 121–124, especially (4.32) and (4.34).
- For the collision score in continuous transport: R. Kong and J. Spanier, [*A new proof of geometric convergence for general transport problems based on sequential correlated sampling methods*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2748403/), author manuscript, §2, (3)–(6), (8)–(12), Theorem 1 and Appendix (A.7). The source uses nonnegative emission and a row or column integral bound, not the signed spectral-radius setting above. Published in *Journal of Computational Physics* 227 (2008), 9762–9777 (not read; unverified).
- For comparison with a terminal payment: H. Ji, M. Mascagni and Y. Li, [*Convergence analysis of Markov chain Monte Carlo linear solvers using Ulam–von Neumann algorithm*](https://www.cs.odu.edu/%7Eyaohang/portfolio/SINUM2013.pdf), *SIAM Journal on Numerical Analysis* 51 (2013), 2107–2122, (1.2)–(1.5), p. 2108, and Theorem 4.2, p. 2117.
- Finite-dimensional rendering: J. T. Kajiya, *The rendering equation*, SIGGRAPH 1986, *Computer Graphics* 20(4) (1986), 143–150, §4, p. 146 (not read; unverified).
- Inverse entries: G. E. Forsythe and R. A. Leibler, *Matrix inversion by a Monte Carlo method*, *Mathematical Tables and Other Aids to Computation* 4 (1950), 127–129, Theorems 1 and 2, p. 128 (not read; unverified); W. R. Wasow, *A note on the inversion of matrices by random walks*, *Mathematical Tables and Other Aids to Computation* 6 (1952), 78–81, pp. 78–79 (not read; unverified).
- Further leads: J. Spanier and E. M. Gelbard, *Monte Carlo Principles and Neutron Transport Problems* (1969), p. 62 (not read; unverified); J. M. Hammersley and D. C. Handscomb, *Monte Carlo Methods* (1964), p. 99 (not read; unverified).
