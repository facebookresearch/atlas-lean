# Detailed balance of ABC-MCMC for the tolerance posterior

Use the assumptions of the ABC-MCMC transition on parameters $K_\varepsilon$:
$\Theta$ is a standard Borel space with σ-finite measure $\lambda$,
$p$ is a finite-valued measurable probability density and $q$ is a finite-valued,
jointly measurable proposal density relative to $\lambda$, normalized at every
current parameter. Write $D=\{\theta:p(\theta)>0\}$ and
$a_\varepsilon(\theta)=P_\theta(A_\varepsilon)$ for the probability that
simulated data pass the tolerance test. Suppose

$$
Z_\varepsilon=\int_\Theta p(\theta)a_\varepsilon(\theta)\,\lambda(d\theta)>0.
$$

Then $K_\varepsilon$ is a Markov kernel on $D$ reversible for the
tolerance-conditioned posterior

$$
\pi_\varepsilon(d\theta)=Z_\varepsilon^{-1}p(\theta)a_\varepsilon(\theta)\,\lambda(d\theta).
$$

That is, for all measurable $B,C\subseteq D$,

$$
\int_B K_\varepsilon(\theta,C)\,\pi_\varepsilon(d\theta)
=\int_C K_\varepsilon(\vartheta,B)\,\pi_\varepsilon(d\vartheta).
$$

In particular, $\int_D K_\varepsilon(\theta,C)\,\pi_\varepsilon(d\theta)=\pi_\varepsilon(C)$.
The hit probability $a_\varepsilon$ may vanish at some parameters.
At $\varepsilon=\infty$, where $A_\infty=\mathcal X$ is the whole data space and
$a_\infty=1$, the target $\pi_\infty$ is the prior and $K_\infty$ is the
Metropolis–Hastings transition for the prior with proposal $q$.

## Depends on

- [ABC-MCMC transition on parameters](abc-mcmc-transition.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Measurability of a constant indicator](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md)
- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Pointwise quotient of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/quotient.md)
- [Partial integrals of jointly measurable functions against an s-finite measure are measurable](../../../../Biology/epidemiology/stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/measurable-lintegral-of-uncurry.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Background

- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md): the hit indicator as a binary observation.
- [Bayes' rule for discrete observations](../bayes-rule/posterior-eq-bayes-posterior.md): its likelihood is $a_\varepsilon$.
- [Rejection ABC returns the tolerance-conditioned posterior](../rejection-sampling/abc-rejection-target-law-and-zero-tolerance-disc.md)
- [Detailed balance for Metropolis–Hastings](../markov-chain-monte-carlo/mh-detailed-balance.md)
- [Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain](pseudo-marginal-mh-exactness-with-unbiased-nonne.md)

## Sources

- P. Marjoram, J. Molitor, V. Plagnol and S. Tavaré, [*Markov chain Monte Carlo without likelihoods*](https://pmc.ncbi.nlm.nih.gov/articles/PMC307566/), PNAS 100 (2003), 15324–15328, MCMC Without Likelihoods, theorem following F5 and its detailed-balance proof with (3) (discrete data); F3′ and F3″ (tolerance targets, also for continuous data).
- A. Lee and K. Łatuszyński, [*Variance bounding and geometric ergodicity of Markov chain Monte Carlo kernels for approximate Bayesian computation*](https://wrap.warwick.ac.uk/64724/2/WRAP_Lee_Biometrika-2014-Lee-655-71.pdf), Biometrika 101 (2014), §1, (2) and the posterior on p. 656; §2, pp. 657–659, detailed balance of $P_{2,N}$ before Algorithm 2, Algorithm 2 with $N=1$ and (5)–(6) (parameter kernel); §3, p. 659 (normalization).
- G. O. Roberts and J. S. Rosenthal, [*General state space Markov chains and MCMC algorithms*](https://arxiv.org/pdf/math/0404033v4), Probability Surveys 1 (2004), §2, Proposition 1 and §2.1, pp. 23–24 of arXiv:math/0404033v4 (invariance from reversibility and the Metropolis–Hastings rule when every simulation passes).
- Mathlib, [reversibility and invariance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Invariance.lean#L55-L69) (measurable-set formulation).
- Background only: C. Andrieu and G. O. Roberts, [*The pseudo-marginal approach for efficient Monte Carlo computations*](https://arxiv.org/pdf/0903.5480v1), arXiv:0903.5480v1, (2.2), (2.9)–(2.10), pp. 6 and 8 (extended target and retained state; arXiv copy treated as unrefereed here). [Annals of Statistics 37 (2009), 697–725](https://doi.org/10.1214/07-AOS574) (not read; unverified).
