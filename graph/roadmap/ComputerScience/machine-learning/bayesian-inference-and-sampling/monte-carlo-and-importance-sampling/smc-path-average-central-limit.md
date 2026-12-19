# Central limit theorem for weighted path averages under multinomial resampling

Fix $1\le n\le p$ in the sequential Monte Carlo sampler with multinomial resampling at every iteration. Use the path targets $P_s$, proposal laws $B_s$, ratios $v_s$, weighted transitions $D_s$ and test classes $\Phi_s$. Assume $1\in\Phi_s$ for every $1\le s\le n$. For a real path test $h\in\Phi_n$, the mean $P_n(h)$ and the variance below are finite. As the number $N$ of particles tends to infinity, the weighted path approximation before selection satisfies

$$
\sqrt N\bigl(P_n^N(h)-P_n(h)\bigr)\ \Rightarrow\ \mathcal N(0,V_n(h)),
\qquad
V_n(h)=\sum_{k=1}^n\int_{E^k}
\bigl[v_k D_{k+1:n}(h-P_n(h))\bigr]^2 B_k\,dx_{1:k}.
$$

Here $\Rightarrow$ denotes convergence in distribution and $\mathcal N(0,0)$ is the point mass at zero. The last term uses the identity operator, including when $n=1$.

## Expansion

- Record the conditional central limit step. Given the weighted particle system at time $s-1$, before selection, the $N$ pairs formed by an ancestor draw and its mutation are independent and identically distributed; treat each pair as one draw. The step needs a central limit theorem for such conditionally independent arrays, with a Lindeberg or Liapunov condition and conditional variances converging in probability, including a zero limiting variance, combined with the limit already obtained at time $s-1$ through conditional characteristic functions (Chopin, Appendix A.1, Lemma A.1, (17)–(22), pp. 17–19, which applies the central limit theorem for triangular arrays of independent variables conditionally, citing Billingsley (1995), p. 362 (not read; unverified)). The [Lindeberg–Feller theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md) for independent rows does not apply directly, and the [martingale central limit theorem under the conditional-variance normalization](../../../../Probability/central-limit-theorems/martingale-clt-under-the-conditional-variance-no/tendsto-in-distribution-martingale-cond.md) gives only the unconditional limit of one step. Add a page for the conditional step and link it under `## Proof depends on`.
- Do not route the induction through the average after resampling: the moment condition on $v_sh$ in $\Phi_s$ does not make $h$ square integrable under the resampled target.

## Depends on

- [Sequential Monte Carlo samplers](sequential-monte-carlo-samplers.md)
- [Weighted particle approximation of a sequential Monte Carlo target](smc-weighted-particle-approximation.md)
- [Recursive moment conditions for sequential Monte Carlo path tests](smc-path-test-classes.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Convergence in distribution through bounded continuous functions](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Cramér–Wold device](../../../../Probability/convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)
- [Lévy's continuity theorem](../../../../Probability/characteristic-functions/levy-continuity-theorem/levy-continuity-of-char-fun.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Delta method](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)

## Sources

- N. Chopin, [*Central limit theorem for sequential Monte Carlo methods and its application to Bayesian inference*](https://arxiv.org/pdf/math/0508594v1), Ann. Statist. 32 (2004), no. 6, 2385–2411, published article read in its IMS electronic reprint arXiv:math/0508594v1 (reprint pagination), §2.2, (2), §2.3, Theorem 1, first limit, pp. 7–8, and (9)–(10), p. 9; Appendix A.1, Lemmas A.1–A.3, pp. 17–20. This is the scalar weighted limit for the path targets, not the limit for the resampled average.
- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), §3.1, pp. 416–417, reduction to path sampling; Appendix A.2, pp. 434–435, (43) for endpoint tests and the reference to Chopin’s Theorem 1.
