# Markov jump counts and rewards

Let $(X_s)_{s \ge 0}$ be a continuous-time Markov chain on a finite state set $S$ with rate matrix $Q = (q_{ab})$ (off-diagonal entries nonnegative, rows summing to zero) and transition matrix $P(t) = e^{Qt}$. For distinct states $a \ne b$ let $N_{ab}(t)$ be the number of jumps from $a$ to $b$ during $[0,t]$ (a **Markov jump** count), and for a state $a$ let $R_a(t) = \int_0^t \mathbf 1[X_s = a]\,ds$ be the time spent in $a$ (a **Markov reward**).

**Theorem.** For all $i, j \in S$ and $t \ge 0$,

$$\mathbb{E}\big[N_{ab}(t)\,\mathbf 1[X_t = j] \mid X_0 = i\big] = q_{ab} \int_0^t P_{ia}(s)\, P_{bj}(t-s)\, ds,$$

$$\mathbb{E}\big[R_a(t)\,\mathbf 1[X_t = j] \mid X_0 = i\big] = \int_0^t P_{ia}(s)\, P_{aj}(t-s)\, ds .$$

Dividing by $P_{ij}(t)$ (when positive) gives the expected number of $a \to b$ jumps, and the expected time in $a$, along a branch of length $t$ conditional on its end states. In matrix form, the first quantity is the $(i,j)$ entry of $q_{ab}\int_0^t e^{Qs} E_{ab}\, e^{Q(t-s)}\, ds$, where $E_{ab}$ is the matrix unit.

## Depends on

- [Rate matrix](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Path of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Law of the driving step sequence of a Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure.md)

## Sources

- M. A. Suchard, P. Lemey, G. Baele, D. L. Ayres, A. J. Drummond and A. Rambaut, "Bayesian phylogenetic and phylodynamic data integration using BEAST 1.10", Virus Evolution 4 (2018) vey016, Section 2 ("Data integration", Markov jumps and Markov rewards), <https://doi.org/10.1093/ve/vey016>, PMCID PMC6007674.
- V. N. Minin and M. A. Suchard, "Counting labeled transitions in continuous-time Markov models of evolution", Journal of Mathematical Biology 56 (2008) 391–412.
- V. N. Minin and M. A. Suchard, "Fast, accurate and simulation-free stochastic mapping", Philosophical Transactions of the Royal Society B 363 (2008) 3985–3995, §2, equations (2.2), (2.3) and (2.11), <https://doi.org/10.1098/rstb.2008.0176>, PMCID PMC2607419: both formulas above are the $(i,j)$ entries of (2.3) with the single labelled transition $a \to b$ and of (2.11) with the reward vector of state $a$.
