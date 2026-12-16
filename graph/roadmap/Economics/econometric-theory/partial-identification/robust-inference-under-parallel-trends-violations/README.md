# Robust inference under restricted violations of parallel trends

If the difference in trends of an event study lies in a polyhedron $\{\delta : A\delta \le d\}$, testing whether a value of a linear target is compatible with the data is a system of linear moment inequalities with linear nuisance parameters, so moment-inequality tests apply; under restrictions on the relative magnitudes of post- and pre-treatment violations, by contrast, every affine estimator has infinite worst-case bias, so fixed-length intervals built from affine estimators are unavailable. The source's conditional and hybrid tests and their uniform size control are not stated here.

## Idea

Testing whether a value $\bar\theta$ of $\theta = l^{\top}\tau_{\mathrm{post}}$ is compatible with the data and with $\delta \in \Delta$ amounts to asking whether some post-treatment effect vector with $l^{\top}\tau_{\mathrm{post}} = \bar\theta$ makes all the linear inequalities $A(\beta - (0, \tau_{\mathrm{post}})) \le d$ hold; after a change of basis the effects other than $\theta$ become nuisance parameters that enter linearly. Profiling them out by a linear program and conditioning on which dual vertex is optimal gives the source's tests, whose critical values come from truncated normal laws. Affine estimators instead need a finite worst-case bias, which bounds on relative magnitudes do not provide.

## Statements

- [Testing a value of the target as linear moment inequalities with linear nuisance parameters](moment-inequality-representation.md): the reduction that makes the tests apply
- [Profiled studentized statistic for linear moment inequalities](profiled-moment-statistic.md): the test statistic
- [Linear independence constraint qualification at a bound of the identified set](licq-at-identified-set-bounds.md): the condition under which the source's power results hold
- [Worst-case bias of an affine estimator under a trend restriction](affine-estimator-worst-case-bias.md): the quantity behind fixed-length intervals
- [Under relative-magnitude restrictions every affine estimator has infinite worst-case bias](relative-magnitude-restrictions-defeat-affine-estimators.md)

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>, Sections 3 and 4.
