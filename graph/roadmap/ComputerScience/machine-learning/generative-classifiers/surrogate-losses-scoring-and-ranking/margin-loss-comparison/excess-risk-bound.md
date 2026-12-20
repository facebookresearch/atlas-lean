# The psi-transform bound on excess classification risk

Let $(X,Y)$ have any probability law on $\mathcal X\times\{-1,1\}$, where $\mathcal X$ is a measurable space. Predict $1$ at a positive score and $-1$ at a negative score, fixing either label at zero. Write $\operatorname{sign}$ for this rule.

For a nonnegative margin loss $\phi:\mathbb R\to[0,\infty)$ with psi-transform $\psi$, define the risks of a measurable score $f:\mathcal X\to\mathbb R$ by

$$
R(f)=\mathbb P\{\operatorname{sign}(f(X))\ne Y\},\qquad
R_\phi(f)=\mathbb E[\phi(Yf(X))].
$$

Write $R^*=\inf_g R(g)$ and $R_\phi^*=\inf_g R_\phi(g)$, both over all measurable real scores on $\mathcal X$. The losses in the expectations are understood to be measurable; $R_\phi(f)$ may be infinite.

For every such $f$,

$$
\psi\big(R(f)-R^*\big)\le R_\phi(f)-R_\phi^*.
$$

## Depends on

- [The psi-transform of a margin loss](psi-transform.md)
- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Optimal conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [Optimal conditional surrogate risk with the wrong sign](../../../supervised-learning/classification-calibrated-losses/wrong-sign-risk.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Symmetry of the optimal risks](../../../supervised-learning/classification-calibrated-losses/opt-risk-one-sub.md)
- [Symmetry of the wrong-sign risks](../../../supervised-learning/classification-calibrated-losses/wrong-sign-risk-one-sub.md)
- [The biconjugate lies below the function](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/biconj-le.md)
- [Plug-in classifier excess risk bound](../../bayes-decision-and-discriminant-analysis/plug-in-classifier-excess-risk-bound.md): the excess-risk identity with the negative label encoded as $0$ and the binary prediction used as the plug-in estimate.
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md) in its closed-interval form for continuous convex functions (`ConvexOn.map_integral_le`), rather than just the linked whole-line form.
- For $\eta(X)=\mathbb P(Y=1\mid X)$, the optimal surrogate risk is $\mathbb E[H(\eta(X))]$. The transform is continuous and $\psi(0)=0$.

## Sources

- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Large Margin Classifiers: Convex Loss, Low Noise, and Convergence Rates*](https://proceedings.neurips.cc/paper/2003/file/5dec707028b05bcbd3a1db5640f842c5-Paper.pdf), Advances in Neural Information Processing Systems 16 (NIPS 2003), §2, Theorem 3(1) and its proof, PDF pp. 4–5 (comparison with ties assigned to $-1$).
- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Convexity, Classification, and Risk Bounds*](https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf), authors’ version of 1 July 2005, §§2.1–2.2, pp. 7–9 (risks, choice at zero and conditional infimum), and §2.3, Theorem 3(1), Lemma 6(1, 6, 8) and proof of Theorem 3(1), pp. 12–16 (comparison and proof prerequisites). Journal of the American Statistical Association 101 (2006), 138–156 (not read; unverified).
- The mathlib Community, *mathlib4*, [`ConvexOn.map_integral_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Integral.lean#L196) (interval form of Jensen’s inequality).
