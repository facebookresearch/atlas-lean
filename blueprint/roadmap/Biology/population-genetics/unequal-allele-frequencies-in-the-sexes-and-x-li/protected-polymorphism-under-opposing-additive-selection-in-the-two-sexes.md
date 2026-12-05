# Protected polymorphism under opposing additive selection in the two sexes

In the model of the page
[Stability of the monomorphic states under differential viability selection in the two sexes](stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md),
let selection be additive and opposed in the two sexes: for $s_m, s_f \in (0, 1)$, the genotypes $A_1A_1$,
$A_1A_2$ and $A_2A_2$ have viabilities

$$w_{m1} = 1, \quad w_{m2} = 1 - \tfrac12s_m, \quad w_{m3} = 1 - s_m \qquad \text{in males},$$

$$w_{f1} = 1 - s_f, \quad w_{f2} = 1 - \tfrac12s_f, \quad w_{f3} = 1 \qquad \text{in females},$$

so that $A_1$ is favored in males and $A_2$ in females. Then the dominant eigenvalues $\lambda_0$ and
$\lambda_1$ of the linearizations at the monomorphic states $(0, 0)$ and $(1, 1)$ satisfy

$$\lambda_0 > 1 \iff s_m > \frac{s_f}{1 + s_f}, \qquad \lambda_1 > 1 \iff s_m < \frac{s_f}{1 - s_f},$$

and $\lambda_0 < 1$, respectively $\lambda_1 < 1$, under the reversed strict inequality. Hence both monomorphic
states are unstable when

$$\frac{s_f}{1 + s_f} < s_m < \frac{s_f}{1 - s_f},$$

the state $(0, 0)$, where $A_1$ is absent, is locally asymptotically stable when $s_m < s_f/(1 + s_f)$, and the
state $(1, 1)$, where $A_2$ is absent, is locally asymptotically stable when $s_m > s_f/(1 - s_f)$.

## Depends on

- [Stability of the monomorphic states under differential viability selection in the two sexes](stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md)

## Proof sketch

With these viabilities,
$\lambda_0 = \frac{w_{f2}}{2w_{f3}} + \frac{w_{m2}}{2w_{m3}} = \frac{1 - s_f/2}{2} + \frac{1 - s_m/2}{2(1 - s_m)}$.
Multiplying the inequality $\lambda_0 > 1$ by $2(1 - s_m) > 0$ and simplifying gives
$s_m(1 + s_f) > s_f$. Likewise
$\lambda_1 = \frac{w_{f2}}{2w_{f1}} + \frac{w_{m2}}{2w_{m1}} = \frac{1 - s_f/2}{2(1 - s_f)} + \frac{1 - s_m/2}{2}$,
and multiplying $\lambda_1 > 1$ by $2(1 - s_f) > 0$ gives $s_f > s_m(1 - s_f)$, that is $s_m < s_f/(1 - s_f)$. The same
computations with the inequalities reversed, or replaced by equalities, give the other cases. The stability
statements then follow from the two items of the page on the stability of the monomorphic states.

## Remarks

These are the conditions (7a) and (7b) of Kidwell, Clegg, Stewart and Prout (p. 178) for the instability of the
monomorphic states under their parametrization $w_{f2} = 1 - h_fs_f$, $w_{m2} = 1 - h_ms_m$, with
$h_m = h_f = \frac12$; they obtain the same conditions whenever $h_m + h_f = 1$ (p. 180). The two curves
$s_f = s_m/(1 - s_m)$ and $s_f = s_m/(1 + s_m)$, which bound the region of admissible polymorphic equilibria in
their analysis of additive selection (p. 174 and Figure 1), are the curves $s_m = s_f/(1 + s_f)$ and
$s_m = s_f/(1 - s_f)$ above. The interval of values of $s_m$ above has length
$\frac{s_f}{1 - s_f} - \frac{s_f}{1 + s_f} = \frac{2s_f^2}{1 - s_f^2}$, which is small compared with $s_f$ when
$s_f$ is small: under weak selection the two intensities must be nearly equal for both alleles to be protected, as
Kidwell, Clegg, Stewart and Prout say in their abstract and on pp. 174–175. An allele lethal in one sex is outside
the model above, whose viabilities are positive. The statement does not address the number or the stability of
polymorphic equilibria; Kidwell, Clegg, Stewart and Prout note that under opposing additive selection the
polymorphic equilibria are stable (p. 175).

## Sources

- J. F. Kidwell, M. T. Clegg, F. M. Stewart and T. Prout, "Regions of stable equilibria for models of differential selection in the two sexes under random mating", *Genetics* 85 (1977), 171–183, <https://doi.org/10.1093/genetics/85.1.171>: p. 173, "Opposing additive selection" (the parametrization, with $s_m, s_f \in (0, 1)$); pp. 174–175 and Figure 1 (the region of polymorphic equilibria and the remark on weak selection); p. 178, (7a) and (7b) (the instability of the monomorphic states, here with $h_m = h_f = \frac12$); p. 180 (the same conditions when $h_m + h_f = 1$). Read in the scanned published version at Europe PMC (PMC1213615).
