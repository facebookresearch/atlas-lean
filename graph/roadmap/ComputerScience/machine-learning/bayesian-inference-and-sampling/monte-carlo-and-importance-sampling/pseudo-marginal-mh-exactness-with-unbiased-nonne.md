# Exact posterior marginal of a pseudo-marginal Metropolis–Hastings chain

Let $\Theta,U$ be standard Borel spaces, $\lambda$ a σ-finite measure on
$\Theta$, $p:\Theta\to[0,\infty)$ a measurable prior density relative to
$\lambda$, and $m$ a probability kernel from $\Theta$ to $U$. Write
$m_\theta=m(\theta,\cdot)$ and use $0\cdot\infty=0$ in nonnegative integrals.
Let the jointly measurable finite estimator $\widehat L(\theta,u)\ge0$ satisfy
$\int\widehat L(\theta,u)m_\theta(du)=L(\theta)$ for every $\theta$, and assume
$0<Z=\int p(\theta)L(\theta)\lambda(d\theta)<\infty$.
Then

$$\overline\pi(d\theta,du)
 =Z^{-1}p(\theta)\widehat L(\theta,u)m_\theta(du)\lambda(d\theta)$$

is a probability measure with exact posterior marginal
$Z^{-1}p(\theta)L(\theta)\lambda(d\theta)$.

Let $q:\Theta\times\Theta\to[0,\infty)$ be a jointly measurable proposal
density with $\int q(\theta,\theta')\lambda(d\theta')=1$ for every $\theta$.
From $(\theta,u)$, propose $\theta'$ with this density relative to $\lambda$.
Conditional on $\theta'$, draw a fresh $u'\sim m_{\theta'}$ independently of
the current state. Accept the proposed pair with probability

$$\min\left(1,
 \frac{p(\theta')\widehat L(\theta',u')q(\theta',\theta)}
 {p(\theta)\widehat L(\theta,u)q(\theta,\theta')}\right).$$

Use acceptance one when the denominator is zero, as in the general
MH convention. On rejection retain **both** $\theta$ and the old $u$;
on acceptance retain the proposed pair. This kernel is reversible and
invariant for $\overline\pi$. Under this stationary law the parameter has
the exact posterior distribution. This is not by itself a convergence
or mixing guarantee.

## Depends on

- [Polish spaces](../../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [σ-finite measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Product σ-algebra from coordinate projections](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/product-sigma-algebras-and-sections/coordinate-product.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Joint measure of a measure and a kernel](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Metropolis–Hastings acceptance probability for densities](../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-acceptance.md)
- [Metropolis–Hastings transition with densities](../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-transition.md)

## Proof depends on

- [Composition of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/composition.md)
- [Pointwise product of measurable maps](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/product.md)
- [Measurability of a constant indicator](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/constant-indicator.md)
- [Measurability of a parameter-dependent kernel integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
- [Tonelli's theorem for a measure and a kernel](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md)
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Reversibility of the Metropolis–Hastings transition with densities](../markov-chain-monte-carlo/metropolis-hastings-with-densities/mh-density-reversibility.md)
- [Reversibility of a Markov kernel implies invariance](../markov-chain-monte-carlo/metropolis-hastings-with-densities/reversible-kernel-invariance.md)

## Limitations

If $\widehat L=L$ deterministically, the parameter chain reduces to
ordinary MH. If its mean is instead $c(\theta)L(\theta)$, with finite
positive resulting evidence, the marginal is proportional to $pcL$;
it equals the desired posterior exactly when $c$ is constant almost
everywhere under that posterior. For example, a uniform two-point prior,
$L=(1,1)$ and $c=(1,2)$ give posterior weights $(1/3,2/3)$ rather than
$(1/2,1/2)$.

Refreshing the current estimate independently before every accept/reject
step is a different, generally inexact algorithm. For a two-point uniform
prior, a proposal that always flips the parameter, estimator $1$ at state
zero and estimator $1/2$ or $7/2$ with equal probabilities at state one,
the exact likelihoods are $(1,2)$ and the desired probability of state
one is $2/3$. Refreshing the current estimate each time gives transition
probabilities $P(0,1)=3/4$ and $P(1,0)=9/14$, hence stationary probability
$7/13$, not $2/3$.

## Sources

- C. Andrieu and G. O. Roberts, *The pseudo-marginal approach for efficient Monte Carlo computations* (2009), <https://doi.org/10.1214/07-AOS574>, <https://arxiv.org/abs/0903.5480>, equations (2.1)–(2.3), (2.9)–(2.10), and pp. 3–4 on retaining versus refreshing the auxiliary state. Equation (2.12) is a different comparison kernel using the tilted conditional auxiliary law, not the implementable kernel above. The finite counterexamples are derived here.
