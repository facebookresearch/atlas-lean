# Unbiasedness of the Russian-roulette path estimator

Let $S$ be finite, $T$ a nonnegative $S \times S$ matrix, $E \in \mathbb{R}^S$ an emission vector, $P$ a row-stochastic matrix with $P_{ij} > 0$ whenever $T_{ij} > 0$, and $q \in (0, 1)^S$ stopping probabilities. From a start state $i$, generate a path $x_0 = i, x_1, \dots, x_N$: at each visited state $x_k$, stop with probability $q_{x_k}$ and otherwise move to $x_{k+1} = j$ with probability $P_{x_k j}$, so that the step $x_k \to j$ has probability $Q_{x_k j} = (1 - q_{x_k}) P_{x_k j}$. Define weights $W_0 = 1$, $W_{k+1} = W_k\, T_{x_k x_{k+1}} / Q_{x_k x_{k+1}}$ and the score $Z = \sum_{k=0}^{N} W_k E_{x_k}$. Then $N$ is almost surely finite with $\Pr[N \ge n] \le (1 - q_{\min})^n$. If the spectral radius of $T$ is less than $1$, then $Z$ is integrable and

$$\mathbb{E}[Z] = \Bigl(\sum_{k \ge 0} T^k E\Bigr)_i,$$

the $i$-th entry of the solution $I$ of $I = E + TI$. If moreover the matrix $K$ with $K_{ij} = T_{ij}^2/Q_{ij}$ (and $0$ where $Q_{ij} = 0$) has spectral radius less than $1$, then $Z$ has finite variance. Neither spectral condition can be dropped: for one state with $T = 1$, $E = P = 1$ and $q = 1/2$ the estimator terminates but the target diverges, and for $T = 1/2$, $E = P = 1$, $q = 4/5$ the target is finite but $K = 5/4$ and the second moment is infinite.

## Depends on

- [Continuation kernel of a stopped Markov chain](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/step-kernel.md)
- [Law of completed paths from a start state](../../../../Probability/laws-of-large-numbers/roulette-path-law/path-pmf.md)
- [Survival mass of paths of length n](../../../../Probability/laws-of-large-numbers/russian-roulette-path-weights-and-masses/survival-mass.md)

## Proof depends on

- [The rendering equation as a fixed-point equation](../the-rendering-equation-as-a-fixed-point-equation.md)
- [Unbiasedness of the visit-sum random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$](visit-sum-estimator-of-inverse-matrix-entries.md)
- [Neumann series under a spectral radius below one](../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/m-matrices-and-inverse-positive-matrices/m-matrices-and-hurwitz-stability/has-sum-pow-of-spectral-radius-lt-one.md)

## Expansion

This page becomes ready once these prerequisites are stated:

- The expectation $\mathbb{E}[Z] = \bigl(\sum_{k \ge 0} T^k E\bigr)_i$, with the integrability of $Z$, for a general emission vector $E$. No source read states it with a proof. [Unbiasedness of the visit-sum random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$](visit-sum-estimator-of-inverse-matrix-entries.md) states the case of an emission vector with one entry $1$ and the others $0$, in the notation of Forsythe and Leibler and of Wasow, with every stop probability positive. Kajiya (Section 4, p. 146) states the estimator for a general vector in its form scored at the stopping state, and says only that taking expected values verifies it. Leads, not read: J. Spanier and E. M. Gelbard, *Monte Carlo Principles and Neutron Transport Problems* (1969), p. 62, which Veach cites for a derivation of this kind for particle tracing (Appendix 4.A, p. 123); R. Kong and J. Spanier, *Journal of Computational Physics* 227 (2008), 9762–9777, whose equations (8)–(11) the module docstring of `MathlibExt/Probability/RoulettePathMass.lean` names for the same setup; and J. M. Hammersley and D. C. Handscomb, *Monte Carlo Methods* (1964).
- The tail bound $\Pr[N \ge n] \le (1 - q_{\min})^n$. No source read states it. Leads: the declarations `RussianRoulette.tsum_listPathWeight_length_gt` (under the law of completed paths, the paths with at least $n$ transitions (lists of more than $n$ states) have total mass equal to the survival mass at level $n$) and `RussianRoulette.survivalMass_le_pow` (the survival mass at level $n$ is at most $c^n$ when the kernel is nonnegative and each of its row sums is at most $c$).
- The clause that $Z$ has finite variance when the spectral radius of $K$ is less than $1$. No source read states it for this estimator. Ji, Mascagni and Li (Theorem 4.2, p. 2117) state the corresponding condition, $\rho(H^*) < 1$ with $H^*_{ij} = H_{ij}^2/P_{ij}$, as necessary and sufficient for the convergence of their Monte Carlo solver, which scores at the stopping state, and Forsythe and Leibler (Theorem 2, p. 128) give the variance of that estimator.
- The two examples showing that neither spectral condition can be dropped. No source read states them.

## Sources

- J. T. Kajiya, "The rendering equation", *SIGGRAPH 1986*, *Computer Graphics* 20(4):143–150, 1986, Section 4, "Finite dimensional version", p. 146
- M. Pharr, W. Jakob and G. Humphreys, *Physically Based Rendering*, 4th ed., MIT Press, 2023, Section 2.2.4 (Russian roulette) and Section 13.2.1 (overview of path tracing), read in the online edition, <https://pbr-book.org/4ed/>
- G. E. Forsythe and R. A. Leibler, "Matrix inversion by a Monte Carlo method", *Mathematical Tables and Other Aids to Computation* 4 (31) (1950), 127–129
- W. R. Wasow, "A note on the inversion of matrices by random walks", *Mathematical Tables and Other Aids to Computation* 6 (38) (1952), 78–81
- E. Veach, *Robust Monte Carlo Methods for Light Transport Simulation*, PhD thesis, Stanford University, 1997, Section 2.7.2 (pp. 67–69) and Appendix 4.A (pp. 121–124)
- H. Ji, M. Mascagni and Y. Li, "Convergence analysis of Markov chain Monte Carlo linear solvers using Ulam–von Neumann algorithm", *SIAM Journal on Numerical Analysis* 51 (4) (2013), 2107–2122, doi:10.1137/130904867
