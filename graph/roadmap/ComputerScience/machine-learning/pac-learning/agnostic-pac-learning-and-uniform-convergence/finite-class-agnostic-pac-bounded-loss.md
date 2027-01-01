# Agnostic PAC sample complexity of finite classes for bounded loss

Let $H$ be finite and nonempty, $Z$ a measurable space and
$\ell:H\times Z\to[0,1]$ a loss with $z\mapsto\ell(h,z)$ measurable for each
$h\in H$. Then $H$ has the uniform convergence property and is agnostically PAC
learnable by empirical risk minimization. For every $\varepsilon,\delta\in(0,1)$,
the least positive uniform convergence threshold $m_H^{\mathrm{UC}}$ and the agnostic
PAC sample complexity $m_H$ satisfy

$$
m_H^{\mathrm{UC}}(\varepsilon,\delta)
\le \left\lceil\frac{\ln(2|H|/\delta)}{2\varepsilon^2}\right\rceil,
$$

$$
m_H(\varepsilon,\delta)
\le m_H^{\mathrm{UC}}(\varepsilon/2,\delta)
\le \left\lceil\frac{2\ln(2|H|/\delta)}{\varepsilon^2}\right\rceil.
$$

The ERM learner returns a member of $H$ minimizing the average loss on the
sample. For any probability law $D$ on $Z$ and any positive sample size
$m\ge m_H^{\mathrm{UC}}(\varepsilon/2,\delta)$, its expected risk is within
$\varepsilon$ of the minimum over $H$ with probability at least $1-\delta$
over $m$ independent draws from $D$. The learner's success event is assumed
measurable.

## Depends on

- [Agnostic PAC learnability with one learner for all sample sizes](agnostic-pac-sample-complexity.md)
- [Learners and proper outputs for a general loss](learners-and-proper-outputs.md)
- [Uniform convergence property and eps-representative samples](uniform-convergence-property-and-eps-representative-samples.md)
- [ERM learner](../empirical-risk-minimization/is-ermlearner.md)
- [Empirical risk minimizer](../empirical-risk-minimization/is-erm.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)
- [Empirical risk](../../generalization-bounds-and-concentration/empirical-risk.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Uniform deviation of the empirical risk over a finite class](../../generalization-bounds-and-concentration/measure-real-exists-abs-empirical-risk-s.md)
- [A nonempty finite class has an ERM learner](../empirical-risk-minimization/exists-is-ermlearner-of-finite.md)
- [Uniform convergence implies ERM is an agnostic PAC learner](uniform-convergence-implies-erm-is-an-agnostic-pac-learner.md)

## Related topics

- [Agnostic PAC learning of a finite class](../sample-complexity-dimensions-compression-and-occam-bounds/agnostic-finite-class/agnostic-finite-class-is-paclearner.md): the binary classification case with 0-1 loss.

## Sources

- S. Shalev-Shwartz and S. Ben-David, [*Understanding Machine Learning: From Theory to Algorithms*](https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf), Cambridge University Press, 2014, authors' copy, §1.6 (Table 1.1, natural logarithm), equation (3.4) and Remark 3.1 (pp. 48 to 49), Definitions 4.1 and 4.3, Lemma 4.2 and Corollary 4.4 (pp. 54 to 55), §4.2, equations (4.1) and (4.2), Lemma 4.5 and Corollary 4.6 (pp. 56 to 57).
