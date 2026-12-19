# Reversibility of the Metropolis–Hastings transition with densities

Let $E$ be a measurable space with σ-finite measure $\lambda$. Let
$p:E\to[0,\infty)$ be measurable with $0<Z=\int_E p\,d\lambda<\infty$,
and let $q:E\times E\to[0,\infty)$ be jointly measurable with
$\int_E q(x,y)\,\lambda(dy)=1$ for every $x\in E$.
Write $\pi(dx)=Z^{-1}p(x)\lambda(dx)$.

The [Metropolis–Hastings transition with densities](mh-density-transition.md)
$P$ for $p,q$ is a Markov kernel reversible with respect to $\pi$:

$$
\pi(dx)P(x,dy)=\pi(dy)P(y,dx)
$$

as measures on $E\times E$ with its product σ-algebra. On a measurable
rectangle $A\times B$ the two sides have masses $\int_A P(x,B)\,\pi(dx)$
and $\int_B P(y,A)\,\pi(dy)$, respectively. Neither $p$ nor $q$ is required
to be strictly positive.

## Depends on

- [Metropolis–Hastings transition with densities](mh-density-transition.md)
- [Markov kernel](../../../../Probability/markov-chains/construction-of-markov-chains/markov-kernel.md)
- [Measurable rectangles](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/measurable-rectangles.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Pointwise quotient of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/quotient.md)
- [Partial integrals of jointly measurable functions against an s-finite measure are measurable](../../../../Biology/epidemiology/stochastic-epidemic-models/stochastic-sir-epidemic-and-its-law-of-large-num/measurable-lintegral-of-uncurry.md)
- [Measurability of sections of a real function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/function-sections-measurable.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity of the integral when one function is measurable](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Detailed balance makes the joint law symmetric](../../../../Probability/bayesian-statistics/function-space-mcmc/map-swap-comp-prod-eq-of-is-reversible.md)

## Background

- [Detailed balance for Metropolis–Hastings](mh-detailed-balance.md)
- [Reversibility of a Markov kernel implies invariance](../../../../Probability/markov-chains/construction-of-markov-chains/reversible-kernel-invariance.md)

## Sources

- Mathlib, [`MeasureTheory.Measure.compProd_apply_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L68-L71) (joint measure on rectangles).

- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, [doi:10.1214/154957804100000024](https://doi.org/10.1214/154957804100000024), [arXiv:math/0404033v4](https://arxiv.org/abs/math/0404033v4), §1.1, (1), p. 21, §2, p. 23 (reversibility), and §2.1, pp. 23–24, Proposition 2 and its proof.
