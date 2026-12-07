# Nowak–Bangham CTL viral-control model

The Nowak–Bangham model extends the three-compartment within-host viral dynamics ODE by adding a cytotoxic T-lymphocyte (CTL) population that proliferates proportionally to infected-cell abundance and lyses infected cells.

**Definition.** Extending the [basic viral dynamics model](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md) for uninfected target cells $T(t) \ge 0$, productively infected cells $I(t) \ge 0$, and free virions $V(t) \ge 0$ with a fourth compartment $Z(t) \ge 0$ representing antigen-specific cytotoxic T lymphocytes (CTLs), fix positive parameters $\lambda, d_T, \beta, d_I, k, c > 0$ together with CTL killing rate $p > 0$, CTL responsiveness (antigen-driven proliferation rate) $c_Z > 0$, and CTL death rate $b > 0$. The **Nowak–Bangham CTL viral-control model** is

$$\frac{dT}{dt} = \lambda - d_T T - \beta T V,$$

$$\frac{dI}{dt} = \beta T V - d_I I - p I Z,$$

$$\frac{dV}{dt} = k I - c V,$$

$$\frac{dZ}{dt} = c_Z I Z - b Z.$$

Its CTL-free viral basic reproduction parameter is $R_0 := \lambda \beta k / (d_T d_I c)$.

## Depends on

- [Basic viral dynamics model and its within-host basic reproductive number](../../../epidemiology/treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)

## Proof depends on

None.

## Sources

- M. A. Nowak and C. R. M. Bangham, "Population dynamics of immune responses to persistent viruses", *Science* 272(5258) (1996), 74–79 (four-variable target-cell, infected-cell, virus, and CTL system), <https://doi.org/10.1126/science.272.5258.74>.
- M. A. Nowak and R. M. May, *Virus Dynamics: Mathematical Principles of Immunology and Virology*, Oxford University Press (2000), Chapter 6, <https://www.worldcat.org/oclc/44693622>.
