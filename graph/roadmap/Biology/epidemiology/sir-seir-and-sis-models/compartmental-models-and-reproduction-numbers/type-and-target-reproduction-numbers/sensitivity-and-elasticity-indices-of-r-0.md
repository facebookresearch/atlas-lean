# Sensitivity and elasticity indices of R_0

To choose control measures, it helps to know which parameters of a disease model most affect the basic reproduction number. This page defines two indices that measure how $R_0$ responds to a change in one parameter.

**Setting.** Let $K$ be a nonnegative next-generation matrix whose entries depend on the parameters of a disease model, and let $R_0 = \rho(K)$, its spectral radius, be the basic reproduction number. Let $\omega$ be a parameter on which $R_0$ depends differentiably.

**Definition.** For a parameter $\omega$ entering $R_0$, the sensitivity index is $\partial R_0/\partial\omega$ and the elasticity index is $\Upsilon_{\omega}^{R_0} = \frac{\partial R_0}{\partial \omega}\,\frac{\omega}{R_0}$, the relative change of $R_0$ per relative change of $\omega$; its sign gives the direction of the effect and its magnitude the relative importance of $\omega$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious Disease Modelling 2(3) (2017) 288–303, Section 4.2, <https://doi.org/10.1016/j.idm.2017.06.002> (PMC6002118).
