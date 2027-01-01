# Stochastic growth rate of random products of projection matrices

Let the environment $e_t$ follow either an i.i.d. sequence with distribution $\nu$ on a finite set of environments, all $\nu_e > 0$, or an ergodic (irreducible and aperiodic) Markov chain on that set started in its stationary distribution, and let $X_e$ be nonnegative $K \times K$ population projection matrices such that (i) every row of every $X_e$ has a positive entry and (ii) there is $R > 0$ such that every product $X_{e_1} \cdots X_{e_R}$ is positive. For the population $N_t = X_{e_t} X_{e_{t-1}} \cdots X_{e_1} N_0$ with $N_0$ positive, the limit

$$a = \lim_{t \to \infty} \frac1t \log N_t(i) = \lim_{t \to \infty} \frac1t \log \frac{\sum_i N_t(i)}{\sum_i N_0(i)}$$

exists almost surely and is deterministic: almost every realization gives the same value, for every stage $i$, because the environmental process is ergodic; it is the stochastic growth rate, the leading Lyapunov exponent of the random matrix product (Steinsaltz, Tuljapurkar and Horvitz, Section 2, under the conditions above). The normalized structure $N_t/\sum_i N_t(i)$ need not converge almost surely; it converges in distribution. The existence of the leading Lyapunov exponent goes back to Furstenberg and Kesten (1960).

## Depends on

- [Independence of the environmental variables in the i.i.d. model](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Equality in distribution of the environmental variables in the i.i.d. model](../../../../../Probability/foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Finite-state Markov chain](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Ergodicity of a finite Markov chain](../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/is-ergodic.md)
- [Stationary distribution of the chain](../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)
- [Forward product of population projection matrices](../forward-product.md)
- [Logarithm of the norm of a random matrix product](../log-norm-product.md)
- [Normalization of a population vector](../normalize.md)

## Proof depends on

- [Ergodicity of the shift under the i.i.d. law](../../../../../Dynamics/ergodic-theory/mixing/ergodic-shift.md)
- [Ergodicity of the shift under the stationary law of an irreducible finite Markov chain](../../../../../Dynamics/ergodic-theory/entropy-of-factors-and-processes/stationary-laws-on-markov-paths.md)
- [Kingman's subadditive ergodic theorem](../../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/kingman-ae-general.md)
- [Furstenberg–Kesten theorem for stationary random matrices with $E \log^+\|X_1\| < \infty$: almost-sure convergence of $\frac1n\log\|X_n \cdots X_1\|$ and constancy of the limit under ergodicity](../furstenberg-kesten.md)
- [Independence of the limiting growth rate from the choice of equivalent matrix norm](../../../../../Dynamics/ergodic-theory/measured-matrix-cocycles/norm-growth.md)
- [Uniform geometric contraction in Hilbert's projective metric](../hilbert-metric-forward-product-le.md)
- [Demographic weak ergodicity for products from an ergodic set of matrices](../tendsto-normalize-sub.md)

## Expansion

1. Finiteness of the matrix norm growth rate under conditions (i)–(ii) and its equality with the growth rates of every stage and of the total population.
2. Convergence in distribution of the normalized structure, as a separate statement.
3. A model satisfying (i)–(ii) in which the normalized structure has no almost-sure limit.

## Sources

- D. Steinsaltz, S. Tuljapurkar and C. Horvitz, Derivatives of the stochastic growth rate, Theor. Popul. Biol. 80 (2011), 1–15; Sections 1–2 in the numbering of the arXiv version, arXiv:1002.1424. <https://doi.org/10.1016/j.tpb.2011.03.004>
- Original result: H. Furstenberg and H. Kesten, Products of random matrices, Ann. Math. Statist. 31 (1960), 457–469. <https://doi.org/10.1214/aoms/1177705909> The existence of the stochastic growth rate as the leading Lyapunov exponent follows Steinsaltz, Tuljapurkar and Horvitz.
