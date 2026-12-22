# Operational model of agonism

The operational model describes an agonist's concentration–effect curve as receptor occupancy passed through a saturable transducer: $E=E_m\,\tau^n[\mathrm A]^n/\bigl((K_A+[\mathrm A])^n+\tau^n[\mathrm A]^n\bigr)$. Here $K_A$ is the agonist's dissociation constant, $E_m$ the system's maximal effect, $\tau$ the transducer ratio (operational efficacy) and $n$ the transducer slope.

**Definition.** Let $K_A>0$ (M), $E_m>0$ (units of effect), $\tau>0$ and $n>0$ (dimensionless), and let $[\mathrm A]\ge0$ be the free agonist concentration at equilibrium. The model has two stages.

- *Occupancy:* the agonist binds one class of independent receptor sites, total concentration $[R_0]$, so occupied receptors are $[AR]=[R_0]\,\theta$ with $\theta=[\mathrm A]/(K_A+[\mathrm A])$, the [single-class binding isotherm](../../biochemistry/protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md).
- *Transduction:* the effect is a Hill function of $[AR]$, $E=E_m[AR]^n/(K_E^n+[AR]^n)$, where $K_E>0$ is the value of $[AR]$ giving half the system maximum; the transducer ratio is $\tau=[R_0]/K_E$.

Eliminating $[AR]$, the **operational model** is

$$E([\mathrm A])=E_m\,\frac{(\tau\theta)^n}{1+(\tau\theta)^n}=\frac{E_m\,\tau^n[\mathrm A]^n}{(K_A+[\mathrm A])^n+\tau^n[\mathrm A]^n},$$

that is, $E_m$ times the [Hill response function](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $1$ and coefficient $n$ evaluated at $\tau\theta$. The case $n=1$ (a hyperbolic transducer) is the original model.

Affinity ($K_A$) and efficacy ($\tau$) are separate parameters. $\tau$ depends on the tissue as well as on the agonist, through the receptor density $[R_0]$ and the coupling constant $K_E$, while $K_A$ belongs to the agonist–receptor pair. Occupancy is assumed non-cooperative, at equilibrium and in free concentration, and the transducer is a model of the whole chain from occupied receptor to measured effect, not of any one biochemical step.

## Context

Graduate pharmacology. The model's location and asymptote ([location and asymptote of the operational model](location-and-asymptote-of-the-operational-model.md)) show how a full agonist can give half its maximal effect while occupying few receptors, the phenomenon called receptor reserve or spare receptors, and why the concentration of half-maximal effect is not an affinity. It extends occupancy theory, in which effect is proportional to occupancy, and reduces to a [baseline-plus-increment Hill response](../pharmacodynamic-response-models/response.md) in $[\mathrm A]$ when $n=1$.

## Depends on

- [Equilibrium occupancy of one class of independent binding sites](../../biochemistry/protein-structure-and-function/ligand-binding-equilibria/single-class-binding-isotherm.md)
- [Hill response function](../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

None.

## Expansion

This page is a definition. Substituting $[AR]=[R_0]\theta$ into the transducer and dividing numerator and denominator by $K_E^n$ gives $E=E_m(\tau\theta)^n/(1+(\tau\theta)^n)$; multiplying by $(K_A+[\mathrm A])^n$ gives the explicit form. For $\tau,\theta\ge0$ the real powers are the ordinary ones, so the Hill page's conventions for negative arguments are not needed.

## Sources

- J. W. Black, P. Leff, N. P. Shankley and J. Wood, "An operational model of pharmacological agonism: the effect of E/[A] curve shape on agonist dissociation constant estimation", *British Journal of Pharmacology* 84(2) (1985) 561–571, <https://doi.org/10.1111/j.1476-5381.1985.tb12941.x>; open-access copy read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2947418/>: section "The operational model" (Eq. (1), occupancy $[AR]=[R_0][\mathrm A]/(K_A+[\mathrm A])$; Eq. (2), the hyperbolic transducer with $K_E$ the value of $[AR]$ for half the maximal effect $E_m$; Eq. (3) and the transducer ratio $\tau$ as operational efficacy; Eqs. (7)–(8), the logistic transducer with slope $n$ and the resulting $E/[\mathrm A]$ function; equations rendered as images, checked against the text and the worked case $n=1$, $[R_0]/K_E=10$).
- J. W. Black and P. Leff, "Operational models of pharmacological agonism", *Proceedings of the Royal Society of London B* 220 (1983) 141–162, <https://doi.org/10.1098/rspb.1983.0093>; only the abstract was read (three parameters $K_A$, $[R_0]$ and $K_E$; hyperbolic occupancy–effect relation deduced from hyperbolic $E/[A]$ curves).
- P. Buchwald, "A receptor model with binding affinity, activation efficacy, and signal amplification parameters for complex fractional response versus occupancy data", *Frontiers in Pharmacology* 10 (2019) 605, <https://doi.org/10.3389/fphar.2019.00605>; read at <https://www.frontiersin.org/journals/pharmacology/articles/10.3389/fphar.2019.00605/full>, Discussion, "Advantage versus other quantitative receptor models" (the operational model's $K_d$ and $\tau$ parameters; the response is limited to $\tau/(\tau+1)$ of the system maximum).
