# Importance sampling of coalescent histories is unbiased for the likelihood

Let $\mathcal H$ be a finite or countable set of genealogical histories, and for a parameter $\theta$ let $P_\theta$ be a joint law of a history $H$ and data $D$ under a coalescent-with-mutation model. For observed data $D$ the likelihood is

$$L(\theta)=\sum_{H\in\mathcal H}P_\theta(D\mid H)\,P_\theta(H)=\sum_{H\in\mathcal H}P_\theta(D,H).$$

Let $Q$ be a proposal law on $\mathcal H$ with $Q(H)>0$ whenever $P_\theta(D,H)>0$. Then the importance weight

$$\widehat L(H)=\frac{P_\theta(D,H)}{Q(H)},\qquad H\sim Q,$$

satisfies $\mathbb E_Q\widehat L=L(\theta)$, so the average of $n$ independent weights is unbiased for $L(\theta)$ for every $n\ge1$. If $L(\theta)>0$, the proposal $Q(H)=P_\theta(H\mid D)$ gives $\widehat L\equiv L(\theta)$ $Q$-almost surely, an estimator of variance zero. The proposals of Griffiths and Tavaré and of Stephens and Donnelly are proposals of this kind on histories that end in the observed sample.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bayes posterior](../bayes-rule/bayes-posterior.md), with the history as the hypothesis and $D$ as the observation
- [Importance-sampling estimate](is-estimate.md) with integrand $1$
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Extended variance](evariance.md)

## Proof depends on

- [The evidence as a sum over hypotheses](../bayes-rule/comp-apply-singleton-eq-tsum.md)
- [Integration against weighted counting measure](../../../../MeasureTheory/integration/weighted-point-masses/lintegral-weighted-counting-of-apply.md)
- [Restricting a sum to a set containing the support](tsum-subtype-eq-of-support-subset.md)
- [Change of measure for importance weights](integral-weight-mul.md)
- [Integrability of constants for finite measures](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Integral of a constant](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Unbiasedness of the importance-sampling estimate](integral-is-estimate.md)
- [Bayes' rule for countably many hypotheses](../bayes-rule/bayes-posterior-apply-singleton.md)
- [Zero extended variance characterizes equality to the integral](evariance-eq-zero-iff.md)
- [Almost everywhere on a countable set](ae-iff-of-countable.md)
- [Nonnegativity of the real value of an extended nonnegative real](../../../../Biology/cancer-genomics/read-depth-mixtures/interval-prob-nonneg.md)

## Expansion

1. **Likelihood and support.** Work on the discrete history space. Set the weight to
   zero off $S=\{H:Q(H)>0\}$. Check that the measure with density $\widehat L$ relative
   to $Q$ has total mass $L(\theta)$ by summing over $S$. Establish integrability and
   unbiasedness for one draw and for every sample size $n\ge 1$, even if $L(\theta)=0$.
2. **Zero variance.** For $L(\theta)>0$, prove the constant-weight identity for the
   posterior. Conversely, among proposals satisfying the support condition, show that
   zero extended variance forces $Q(H)=P_\theta(H\mid D)$ for every history. Account
   both for histories outside $S$ and for any histories in $S$ with zero joint mass.
   Check the support condition for the two named proposals separately from optimality.
3. **Likelihood estimator.** Record that $\widehat L$ is nonnegative and unbiased for
   each fixed $\theta$. To use it in [pseudo-marginal Metropolis–Hastings](pseudo-marginal-mh-exactness-with-unbiased-nonne.md),
   check the remaining hypotheses separately, including joint measurability of the
   estimator and a finite, strictly positive normalizing constant for the posterior.

## Related topics

- Mutation model: [The number of segregating sites is conditionally Poisson](../../../../Biology/coalescent-theory/site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/has-cond-distrib-seg-sites-of-mutation.md)

## Sources

- M. Stephens and P. Donnelly, *Inference in molecular population genetics*, J. R. Stat. Soc. B 62 (2000), 605–635, <https://ideas.repec.org/a/bla/jorssb/v62y2000i4p605-635.html>, importance sampling in coalescent inference.
- R. C. Griffiths and S. Tavaré, *Simulating probability distributions in the coalescent* (1994), Griffiths–Tavaré proposal.
