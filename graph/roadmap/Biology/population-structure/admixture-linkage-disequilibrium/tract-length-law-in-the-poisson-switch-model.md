# Count-sampled and position-sampled ancestry tract lengths

In the stationary [Poisson-relabeling model](poisson-switch-markov-model-of-local-ancestry-al.md),
let $T>0$ and $0<\alpha<1$. A tract is a maximal interval of one ancestry,
not an interval between arbitrary candidate points.
An $A$ tract sampled by its start point (the stationary count/Palm law)
has length $L_A\sim\operatorname{Exp}(\lambda_A)$, with
$\lambda_A=(1-\alpha)T$. Similarly
$L_B\sim\operatorname{Exp}(\lambda_B)$ with $\lambda_B=\alpha T$.
The intensity of $A$-tract starts is $\alpha(1-\alpha)T$ per Morgan,
and the total ancestry-change intensity is twice this.

At a fixed genomic position, conditional on ancestry $A$, the length of
the entire containing tract instead has density
$\lambda_A^2\ell e^{-\lambda_A\ell}$ for $\ell>0$, namely
$\operatorname{Gamma}(2,\text{rate }\lambda_A)$.
Its mean is $2/\lambda_A$, twice the count-sampled mean.

## Depends on

- [Stationary Poisson-relabeling ancestry model](poisson-switch-markov-model-of-local-ancestry-al.md): rate-$T$ candidate points and independent interval labels.
- [Palm probability and inversion](../../../Probability/point-processes/palm-calculus-and-point-processes/palm-inversion-and-exchange-formulas.md): sampling by starts per unit length and stationary occupation between successive starts.

## Proof depends on

- [Slivnyak–Mecke formula](../../../Probability/point-processes/palm-calculus-and-point-processes/slivnyak-palm-distribution-of-poisson-process.md): the Palm law of the unlabelled candidate process.
- [Independent thinning](../../../Probability/point-processes/poisson-processes/thinning-2.md): the rate of future candidates bearing a specified label.
- [Exponential interarrival times](../../../Probability/point-processes/poisson-processes/has-law-interarrival.md): the first waiting time in a Poisson process of positive rate.
- [Independent interarrival times](../../../Probability/point-processes/poisson-processes/i-indep-fun-interarrival.md): independence of successive candidate gaps.
- [Geometric measure](../../../Probability/distributions/discrete/the-geometric-law-counting-failures-before-succe/a-geometric-measure-on-the-number-of-failures.md): the failures-before-success convention for Mathlib's `ProbabilityTheory.geometricMeasure`.
- [Exponential mean](../../../Probability/distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md): the reciprocal-rate mean of `ProbabilityTheory.expMeasure`.
- [Erlang density](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-pdfreal-nat-cast.md): the density of `ProbabilityTheory.gammaMeasure` at positive integer shape.
- [Gamma mean](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/integral-id-gamma-measure.md): the mean in the shape–rate convention.

## Expansion

- The intensity of starts in each direction of ancestry change.
- The law of future labelled candidates under each tract-start Palm law.
- The geometric number of candidate intervals in a count-sampled $A$ tract.
- The Laplace transform of the total length of those intervals.
- Length bias for the entire tract at a fixed position conditional on ancestry $A$.
- Independent exponential distances to the two endpoints conditional on ancestry $A$.
- The mean number of $A$ tracts meeting a finite window, including the left-edge contribution.
- Failure of the untruncated exponential law for lengths clipped to a finite window.
- Divergence of the mean $A$-tract length as $\alpha\uparrow1$.
- The absence of $A$ tracts at $\alpha=0$ and the single unbounded $A$ tract at $\alpha=1$.

## Sources

- S. Gravel, *Population genetics models of local ancestry* (2012), <https://doi.org/10.1534/genetics.112.139808>, <https://arxiv.org/abs/1202.4811>, equation (1). Its exposure is $t-1$. Count-versus-position sampling and the boundary/window qualifications are derived here.
