# Impossibility results for nondifferentiable functionals

In a parametric model that is differentiable in quadratic mean with nonsingular information, if the target function of the parameter has one-sided directional derivatives at the true value but is not differentiable there, as with the minimum or maximum of several means, then no estimator sequence is locally asymptotically unbiased or regular, and none is locally asymptotically quantile unbiased with a limit law at the true value whose distribution function has a positive derivative at $0$.

## Idea

In large samples a smooth model behaves like observing one draw of $N(h, J_0^{-1})$, and the target behaves like its directional derivative $\dot\kappa(h)$, which is positively homogeneous. In that normal shift model, the expectation of any estimator is a smooth function of $h$, so an unbiased estimator of $\dot\kappa$ makes $\dot\kappa(h) = \dot\kappa(\gamma h) / \gamma$ equal to its derivative along the ray, which is linear in $h$. Nondifferentiable targets, such as intersection bounds and support functions of identified sets, therefore admit no bias correction that removes the bias entirely, and their estimators have nonstandard limit distributions.

## Statements

- [No locally asymptotically unbiased or regular estimators of a nondifferentiable function of the parameter](no-unbiased-or-regular-estimators-of-nondifferentiable-functionals.md)
- [An unbiased estimator of a positively homogeneous estimand in the normal shift model forces linearity](unbiased-estimation-in-the-normal-shift-model-forces-linearity.md)

## Sources

- K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable functionals", *Econometrica* 80(4):1769–1790, 2012, <https://doi.org/10.3982/ECTA8681>, Sections 2–3 and the Appendix.
