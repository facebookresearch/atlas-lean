# A common continuous directing process for the finite-type lookdown

Let $E$ be nonempty and finite, with $d$ types, and let $X$ be the [infinite shifting lookdown process](infinite-level-lookdown-process-finite-type-spac.md), started conditionally iid given a random law $\mu_0$. Use its common independent drivers, with mutation intensity $\theta/2$ per level. Define the empirical vector in the simplex by $Z_N^a(t)=N^{-1}\sum_{j=1}^N\mathbf1_{\{X_j(t)=a\}}$. There is a continuous simplex-valued process $Z$, with $Z(0)=\mu_0$ almost surely, such that on one probability-one event

$$\lim_{N\to\infty}\sup_{0\le t\le T}\|Z_N(t)-Z(t)\|_\infty=0\qquad\text{for every finite }T.$$

In particular convergence holds in probability uniformly on compact intervals and almost surely in the usual Skorokhod path topology. For each fixed time $t$, the level types are conditionally iid with directing law $Z(t)$; for every finite $m$ and $f:E^m\to\mathbb R$,

$$\mathbb E[f(X_1(t),\ldots,X_m(t))\mid Z(t)]=\langle f,Z(t)^{\otimes m}\rangle.$$

This fixed-time assertion does not, by itself, assert a conditional law given the entire past of $Z$.

## Unordered Moran corollary

The empirical path law of the unordered model equals that of each ordered prefix. Hence the corresponding unordered empirical processes converge weakly to $Z$. More generally, if their initial empirical laws on the finite simplex converge weakly to the law of $\mu_0$, the same conclusion holds, with future clocks independent of the initial state.

## Scope

This is a finite-type argument. The statement does not use a de Finetti theorem for general type spaces, and a centered exchangeable martingale average is not assumed to concentrate around zero merely because it is centered. Existence and uniqueness for the martingale problem are separate questions.

## Depends on

- [Infinite-level lookdown process on a finite type space](infinite-level-lookdown-process-finite-type-spac.md)
- [Moran particle system with bounded mutation on a compact type space](moran-particle-system-with-feller-mutation-on-a.md), for the unordered model with rate $1/2$ per directed pair.
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md), for conditioning on $Z(t)$.
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md), for the path topology on finite intervals.

## Proof depends on

- [The finite-level lookdown process: consistency, exchangeability and fixed-time sampling](finite-level-lookdown-process-and-projective-con.md), for equality of the ordered and unordered empirical path laws.
- [Backwards martingale convergence theorem, almost sure convergence](../../../../Probability/martingales/backwards-martingales-and-l-vy-s-downward-theore/backwards-martingale-ae-tendsto.md), for the limit of each empirical frequency at a fixed time.
- [Uniform sampling without replacement](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/kruskal-wallis-fourth-moments/perm-average-embedding.md), for the law of the ordered distinct indices.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for limits of bounded expectations.
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), for extension of the sampling identity to Borel events.
- [Two-sided Hoeffding inequality for Bernoulli sums](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/hoeffding-bernoulli-sum-abs-tail.md), for deviations under each iid law.
- [Finite sums of independent Poisson variables are Poisson](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure.md), for the combined event count in a grid cell.
- [Exponential Poisson martingale](../../../../Probability/point-processes/poisson-processes/poisson-martingales/exponential-poisson-martingale.md), for the exponential moment of the count.
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md), for the count tail bound.
- [First Borel–Cantelli lemma for outer measures](../../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md), for almost-sure finiteness of the exceptional blocks.
- [Uniform convergence to a pointwise limit of a uniformly Cauchy family](../../../../Analysis/banach-spaces/normed-spaces/two-norms-on-continuous-functions/uniform-cauchy-limits-in-the-maximum-norm/pointwise-to-uniform.md), for uniform convergence on each finite interval.
- [Borel sigma-algebra of D equals the coordinate sigma-algebra; fdd determine laws](../../../../Probability/convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md), for path measurability on finite intervals.
- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md), for the initial empirical limit under each iid law.
- [Skorokhod representation theorem](../../../../Probability/convergence-of-measures/skorokhod-representation-theorem/skorokhod-representation.md), for an almost surely convergent coupling of initial empirical vectors.
- [The coupling inequality](../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-and-couplings-on-finite-spaces/tv-dist-le-prob-ne.md), for the total variation bound by the mismatched fraction.
- [Ville's maximal inequality on a finite horizon](../../../../Probability/hypothesis-testing/sequential-tests-and-quickest-change-detection/anytime-valid-confidence-sequences/ville-maximal-ineq-finite.md), for supermartingale crossings on finite time grids.
- [Converging together in a pseudo-emetric space](../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-of-eventually-ed.md), for preservation of weak limits under perturbations vanishing in probability.

## Expansion

### Fixed-time sampling and concentration

- **Reverse-martingale identity.** At fixed $t$, let $\mathcal G_N$ be generated by the unordered sample of the first $N$ levels and the levels above $N$. For each type $a$, $Z_N^a(t)=\mathbb E[\mathbf1_{\{X_1(t)=a\}}\mid\mathcal G_N]$ almost surely. The limiting vector is invariant under finite permutations of the levels.
- **Finite-alphabet sampling.** For $N\ge m$, the average of $f$ over ordered distinct $m$-tuples of indices among the first $N$ levels differs from $\langle f,Z_N(t)^{\otimes m}\rangle$ by at most $m(m-1)\|f\|_\infty/N$. The fixed-time empirical limit directs the conditional iid law.
- **Prefix concentration.** For $1\le M\le N$, $\varepsilon>0$ and each type $a$,

    $$\mathbb P\bigl(|Z_N^a(t)-Z_M^a(t)|>\varepsilon\bigr)\le4\exp(-M\varepsilon^2/2).$$

### One null set and uniform convergence

For an integer $T\ge1$ and dyadic $M=2^r$, let $\delta_M=M^{-4}$ and $\varepsilon_M=M^{-1/4}$. The grid on $[0,T]$ has spacing $\delta_M$.

- **Grid comparison.** The probability that $\|Z_N(t)-Z_M(t)\|_\infty>\varepsilon_M$ at some grid point for some $M\le N\le2M$ is at most

    $$4d(M+1)(TM^4+1)\exp(-\sqrt M/2).$$

- **Cell oscillation.** The first $2M$ levels have total driving rate $\binom{2M}{2}+M\theta$. The event count $J$ in a cell is Poisson with mean at most $\lambda_M=2M^{-2}+\theta M^{-3}$. The oscillation of each $Z_N$, $M\le N\le 2M$, in the supremum norm in that cell is at most $J/M$. The probability that any cell has $J>M^{3/4}$ is at most

    $$(TM^4+1)\exp\bigl((e-1)\lambda_M-M^{3/4}\bigr).$$

- **Uniform block bound.** Both probability bounds are summable over dyadic $M$. On a single event of probability one, for every integer $T\ge1$ and all sufficiently large dyadic $M$,

    $$\max_{M\le N\le2M}\sup_{0\le t\le T}\|Z_N(t)-Z_M(t)\|_\infty\le3\varepsilon_M.$$

- **Path regularity and measurability.** The full sequence is uniformly Cauchy on compact intervals. Each $Z_N$ has jumps of size at most $1/N$ almost surely. The common limit is càdlàg with no jumps and agrees almost surely at each fixed time with the reverse-martingale limit. The empirical paths and the limit are measurable in the Skorokhod space on $[0,\infty)$.

### Unordered Moran coupling

- **Initial matching.** Under the weak convergence hypothesis of the corollary, the initial populations admit a coupling with conditionally iid $\mu_0$ samples in which the minimum mismatched fraction $D_N(0)$ under relabelling equals the empirical total variation distance and tends to zero in mean.
- **Mismatch supermartingale.** For the two unordered populations with this matching and common reproduction arrows and mutation marks, the mismatched fraction $D_N(t)$ is a bounded nonnegative supermartingale dominating the empirical total variation distance. For $T<\infty$ and $\varepsilon>0$,

    $$\mathbb P\bigl(\sup_{0\le t\le T}D_N(t)>\varepsilon\bigr)\le\mathbb E[D_N(0)]/\varepsilon.$$

## Sources

- M. Birkner, *Stochastic population models*, lecture notes, Johannes Gutenberg-Universität Mainz, 2025/26, <https://www.staff.uni-mainz.de/birkner/SPM2526/StochPopModels_25-26.pdf>, Sec. 1.5, Remark 1.5.4, Theorem 1.5.5, Proposition 1.5.7 and Corollary 1.5.6. The finite-type proof above uses the fixed-time reverse-martingale/sampling argument and a direct Poisson event-count bound to make the common null set explicit.
