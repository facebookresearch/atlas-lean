# Conditional risk identities for classification with rejection

Let $X$ be a feature in a measurable space $\mathcal X$ and $Y\in\{-1,1\}$ a label, with any joint probability law.
Write $\eta:\mathcal X\to[0,1]$ for a measurable version of $x\mapsto\mathbb P(Y=1\mid X=x)$.
For $0<d\le 1/2$, $0\le\delta<1$ and every measurable $f:\mathcal X\to\mathbb R$,

$$
\begin{aligned}
L_{d,\delta}(f)&=\mathbb E\big[c_{b_\delta(f(X))}(\eta(X))\big],\\
L_{\phi_d}(f)&=\mathbb E\big[C_{\eta(X)}(f(X))\big].
\end{aligned}
$$

Here $b_\delta$ rejects scores in $[-\delta,\delta]$ and otherwise predicts their sign,
$c_b(p)$ is the cost of action $b$ averaged at positive-label probability $p$, and
$C_p(z)=p\phi_d(z)+(1-p)\phi_d(-z)$ uses the generalized hinge loss.
The second identity is in $[0,\infty]$ and does not require integrability.

## Depends on

- [Risk of a binary score with a reject option](binary-reject-option-risk.md)
- [Generalized hinge loss for classification with rejection](generalized-hinge-loss.md)
- [Conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Regular conditional distribution (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Change of variables formula for expected values](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/change-of-variables/expectation-change-of-variables.md) for nonnegative losses.
- [The conditional distribution kernel is a regular conditional distribution](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/cond-distrib-is-regular-conditional-dist.md). The finite discrete label space is standard Borel; the feature space need only be measurable.
- Disintegration of the joint law and iterated integration of nonnegative measurable functions against the conditional kernel (`ProbabilityTheory.compProd_map_condDistrib` and `MeasureTheory.Measure.lintegral_compProd`).
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §1, pp. 1823–1824, (1); §2, proof of Proposition 1, (3), pp. 1825–1826, and opening of the proof of Theorem 2, p. 1828.
- Mathlib, [`ProbabilityTheory.compProd_map_condDistrib`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/CondDistrib.lean#L81-L83) for the joint law and [`MeasureTheory.Measure.lintegral_compProd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean#L182-L186) for the nonnegative integral, including infinite risk.
