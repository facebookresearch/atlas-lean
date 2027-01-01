# Power bounds for excess classification risk

Consider the classification and surrogate risks $R$ and $R_\phi$ for a binary law on $\mathcal X\times\{-1,1\}$, with either fixed label at score zero. Let $\phi:\mathbb R\to[0,\infty)$ be convex and differentiable at zero with $\phi'(0)<0$. Write $H(\eta)$ for its optimal conditional risk at positive-label probability $\eta$.

The power comparison to verify is that if $c>0$ and $s\ge 1$ are real and

$$
|\tfrac12-\eta|^s\le c^s\big(\phi(0)-H(\eta)\big)\qquad(0\le\eta\le 1),
$$

then for every measurable $f:\mathcal X\to\mathbb R$,

$$
R(f)-R^*\le 2c\,\big(R_\phi(f)-R_\phi^*\big)^{1/s},
$$

where the starred risks are infima over all measurable real scores.

## Expansion

- Verify the power comparison with the factor $2c$, including the case of infinite surrogate risk.
- Check the hypothesis with $s=1$ for $\max\{1-\alpha,0\}$ and $s=2$ for $e^{-\alpha}$ using their conditional infima.
- Compute $H$ for $\log(1+e^{-\alpha})$ and the untruncated square $(1-\alpha)^2$, including the endpoints, and verify the hypothesis with $s=2$ for each.

## Depends on

- [σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Optimal conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [Real power of a real number](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Classification calibration of convex margin surrogates](../../../supervised-learning/classification-calibrated-losses/classification-calibration-of-convex-margin-surrogates.md)
- [The psi-transform bound on excess classification risk](excess-risk-bound.md)

## Proof depends on

- [The psi-transform of a margin loss](psi-transform.md)
- [The psi-transform for a convex calibrated loss](convex-calibrated-transform.md)
- [The psi-transform of the hinge loss](hinge-transform.md)
- [The psi-transform of the exponential loss](exponential-transform.md)
- [Jensen's inequality](../../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Sources

- T. Zhang, [*Statistical behavior and consistency of classification methods based on convex risk minimization*](https://doi.org/10.1214/aos/1079120130), Annals of Statistics 32(1) (2004), §2 (power comparison) and §3 (examples) (not read; unverified).
- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Convexity, Classification, and Risk Bounds*](https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf), authors’ version of 1 July 2005, §2.3, Theorems 3(1) and 4, pp. 12–13 (transform comparison), and §2.4, Examples 2 and 4, pp. 17 and 19–20 (exponential and hinge transforms). Journal of the American Statistical Association 101 (2006), 138–156 (not read; unverified).
