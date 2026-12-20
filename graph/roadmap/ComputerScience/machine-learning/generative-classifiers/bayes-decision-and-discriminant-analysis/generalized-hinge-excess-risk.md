# Excess-risk bounds for generalized hinge loss with a reject option

Let $X$ take values in a measurable space $\mathcal X$ and $Y$ in $\{-1,1\}$, with any joint probability law.
Fix a rejection cost $0<d<1/2$. For every measurable score $f:\mathcal X\to\mathbb R$, write
$\Delta_\phi(f)=L_{\phi_d}(f)-L_{\phi_d}^*$ for its excess generalized hinge risk in $[0,\infty]$.
The optimum $L_{\phi_d}^*$ is finite. Subtract it in the usual way from a finite risk and set
$\Delta_\phi(f)=+\infty$ when $L_{\phi_d}(f)=+\infty$.
Let $L_{d,\delta}$ be the risk of rejecting on $[-\delta,\delta]$, including the endpoints,
and predicting the sign of the score elsewhere. Then

$$
\begin{aligned}
L_{d,\delta}(f)-L_d^*&\le (d/\delta)\,\Delta_\phi(f) && (0<\delta\le 1/2),\\
L_{d,\delta}(f)-L_d^*&\le \Delta_\phi(f) && (1/2\le\delta\le 1-d).
\end{aligned}
$$

Both optima are over all measurable scores. At $\delta=1/2$ the first bound has factor $2d$.
For any sequence of such scores $f_n$, suppose $L_{\phi_d}(f_n)\to L_{\phi_d}^*$ in $[0,\infty]$:
for every real $\varepsilon>0$, all sufficiently large $n$ satisfy

$$
L_{\phi_d}^*\le L_{\phi_d}(f_n)\le L_{\phi_d}^*+\varepsilon.
$$

Then $L_{d,1/2}(f_n)\to L_d^*$ in $\mathbb R$.

## Depends on

- [Risk of a binary score with a reject option](binary-reject-option-risk.md)
- [Generalized hinge loss for classification with rejection](generalized-hinge-loss.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Convergence to a real limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/limit.md) for the reject-option risks in the conclusion.

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [A Bayes score for both rejection and generalized hinge loss](generalized-hinge-bayes-score.md)
- [Conditional excess risk for each reject-option action](reject-option-conditional-comparison.md)
- [Conditional risk identities for classification with rejection](reject-option-conditional-risk-identities.md)
- [Monotonicity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono.md)
- [Additivity and positive homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)
- [Squeeze theorem for limits in an order topology](../../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md)

## Related topics

- [Classification calibration of convex margin surrogates](../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)

## Sources

- P. L. Bartlett and M. H. Wegkamp, [*Classification with a Reject Option using a Hinge Loss*](https://jmlr.org/papers/volume9/bartlett08a/bartlett08a.pdf), Journal of Machine Learning Research 9 (2008), §1, p. 1825, risk transfer; §2, Theorem 2 (reject-option bounds), Remark 3 and proof, pp. 1826–1828; §4, p. 1830, convergence to Bayes risk.
- Mathlib, [Subtraction of a finite value from infinity (`ENNReal.top_sub`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/ENNReal/Operations.lean#L300) and [convergence to a finite value (`ENNReal.tendsto_nhds`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/ENNReal/Lemmas.lean#L236-L238) for the extended nonnegative risks.
