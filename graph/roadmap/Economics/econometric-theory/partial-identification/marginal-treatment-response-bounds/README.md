# Bounds on treatment parameters from IV-like estimands

In the instrumental variable model with a binary treatment and weakly separable selection, every IV-like estimand $E[s(D, Z) Y]$ is a known linear functional of the marginal treatment response functions $(m_0, m_1)$; hence, for any convex set of admissible MTR functions, the values of a target treatment parameter consistent with a chosen family of IV-like estimands form a set whose closure is the interval between the infimum and the supremum of the target functional over the MTR functions that reproduce those estimands (or the set is empty).

## Idea

Linear IV, OLS and two-stage least squares coefficients each average marginal treatment responses with known weights, but over subpopulations set by the instrument, not the ones a policy question concerns. Writing both what the data reveal and what the researcher wants to know as linear functionals of the same unknown functions turns extrapolation into optimization: maximize and minimize the target over all response functions compatible with the estimands and with the maintained shape restrictions. Point identification is the special case in which the linear constraints pin down the target.

## Statements

- [The identified set of a target parameter given IV-like estimands is an interval](identified-set-for-the-target-parameter.md)
- [Instrumental variable model with weakly separable selection, MTR functions and IV-like estimands](iv-model-with-weakly-separable-selection.md): the model and the objects
- [IV-like estimands are weighted integrals of the MTR functions](iv-like-estimands-as-weighted-mtr-integrals.md): the linear constraints

## Sources

- M. Mogstad, A. Santos and A. Torgovitsky, "Using instrumental variables for inference about policy relevant treatment parameters", *Econometrica* 86(5):1589–1619, 2018, <https://doi.org/10.3982/ECTA15463>, Section 2.
