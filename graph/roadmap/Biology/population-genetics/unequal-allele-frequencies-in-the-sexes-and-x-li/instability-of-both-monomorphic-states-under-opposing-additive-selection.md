# Instability of both monomorphic states under opposing additive selection in the two sexes

In the model of the page
[Stability of the monomorphic states under differential viability selection in the two sexes](stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md),
let selection be additive and opposed in the two sexes: for $s_m, s_f \in (0, 1)$, the genotypes $A_1A_1$,
$A_1A_2$ and $A_2A_2$ have viabilities

$$w_{m1} = 1, \quad w_{m2} = 1 - \tfrac12s_m, \quad w_{m3} = 1 - s_m \qquad \text{in males},$$

$$w_{f1} = 1 - s_f, \quad w_{f2} = 1 - \tfrac12s_f, \quad w_{f3} = 1 \qquad \text{in females},$$

so that $A_1$ is favored in males and $A_2$ in females. Then both monomorphic states, $(0, 0)$, where $A_1$ is
absent, and $(1, 1)$, where $A_2$ is absent, are unstable when

$$\frac{s_f}{1 + s_f} < s_m < \frac{s_f}{1 - s_f}.$$

## Depends on

- [Stability of the monomorphic states under differential viability selection in the two sexes](stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md)

## Proof sketch

Derived here. With these viabilities,
$\lambda_0 = \frac{w_{f2}}{2w_{f3}} + \frac{w_{m2}}{2w_{m3}} = \frac{1 - s_f/2}{2} + \frac{1 - s_m/2}{2(1 - s_m)}$.
Multiplying the inequality $\lambda_0 > 1$ by $2(1 - s_m) > 0$ and simplifying gives
$s_m(1 + s_f) > s_f$. Likewise
$\lambda_1 = \frac{w_{f2}}{2w_{f1}} + \frac{w_{m2}}{2w_{m1}} = \frac{1 - s_f/2}{2(1 - s_f)} + \frac{1 - s_m/2}{2}$,
and multiplying $\lambda_1 > 1$ by $2(1 - s_f) > 0$ gives $s_f > s_m(1 - s_f)$, that is $s_m < s_f/(1 - s_f)$. So on
the interval of the statement $\lambda_0 > 1$ and $\lambda_1 > 1$, and both states are unstable by the two items
of the page on the stability of the monomorphic states.

## Remarks

The two inequalities are the conditions (7a) and (7b) of Kidwell, Clegg, Stewart and Prout (p. 178) for the
instability of the trivial equilibria under their parametrization $w_{f2} = 1 - h_fs_f$, $w_{m2} = 1 - h_ms_m$,
with $h_m = h_f = \frac12$; they state the same conditions whenever $h_m + h_f = 1$ (p. 180). For weak selection
"the selection intensities must be of approximately the same magnitude in the sexes" (abstract), and
"e.g., $s_m, s_f < 0.3$ can maintain variability only if the selection intensities are approximately equal"
(pp. 174–175). The source takes $s_m, s_f \in (0, 1)$ (p. 173) but also treats $s = 1$, an allele lethal in one
sex (pp. 173, 175); the statement excludes it. Kidwell, Clegg, Stewart and Prout note that under opposing additive
selection the polymorphic equilibria are always stable (p. 175).

## Expansion

The following are derived here by substitution into (4a) and (4b), not stated in the source.

- $\lambda_0 > 1$ exactly when $s_m > s_f/(1 + s_f)$, and $\lambda_1 > 1$ exactly when $s_m < s_f/(1 - s_f)$; the
  reversed strict inequalities give $\lambda_0 < 1$ and $\lambda_1 < 1$. So $(0, 0)$ is locally asymptotically
  stable when $s_m < s_f/(1 + s_f)$, and $(1, 1)$ when $s_m > s_f/(1 - s_f)$.
- The curves $s_f = s_m/(1 - s_m)$ and $s_f = s_m/(1 + s_m)$, which bound the region of admissible polymorphic
  equilibria on p. 174 and in Figure 1, are the curves $s_m = s_f/(1 + s_f)$ and $s_m = s_f/(1 - s_f)$.
- The interval of the statement has length
  $\frac{s_f}{1 - s_f} - \frac{s_f}{1 + s_f} = \frac{2s_f^2}{1 - s_f^2}$.

## Sources

- J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, "Regions of stable equilibria for models of differential selection in the two sexes under random mating", *Genetics* 85 (1977), 171–183, <https://doi.org/10.1093/genetics/85.1.171>: abstract; p. 173, "Opposing additive selection" (the parametrization, with $s_m, s_f \in (0, 1)$); pp. 174–175 and Figure 1 (the region of polymorphic equilibria, weak selection and the lethal case); p. 178, (7a) and (7b) (the instability of the trivial equilibria, here with $h_m = h_f = \frac12$); p. 180 (the same conditions when $h_m + h_f = 1$). Read in the scanned published version at Europe PMC (PMC1213615).
