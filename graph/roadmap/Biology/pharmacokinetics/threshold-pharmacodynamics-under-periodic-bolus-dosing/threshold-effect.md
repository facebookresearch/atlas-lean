# Threshold pharmacodynamic effect

The piecewise-linear (hybrid) drug effect $\gamma(u)$
at concentration $u$, with lower threshold `θlo` ($\underline\theta$, the minimum effective
concentration), upper threshold `θhi` ($\overline\theta$, the maximum effective concentration)
and slope $q$: it is $0$ if $u < \underline\theta$, otherwise $q (u - \underline\theta)$ if
$u < \overline\theta$, and otherwise $q (\overline\theta - \underline\theta)$.

## Sources

- X. Li, L. Qian, M. L. Bittner and E. R. Dougherty, *A systems biology approach in therapeutic response study for different dosing regimens: a modeling study of drug effects on tumor growth using hybrid systems*, Cancer Informatics 11 (2012), 41–60, Eq. (12).
