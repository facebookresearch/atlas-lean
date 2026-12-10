# Mean occupancy as a logarithmic derivative of the binding polynomial

Holding the association constants fixed, the mean number of ligands bound to a multisite macromolecule equals the logarithmic derivative of its binding polynomial with respect to the free ligand concentration: $\langle i \rangle(x) = x\,P'(x)/P(x) = d\ln P / d\ln x$ for every $x > 0$.

**Setting.** Let $P(x) = \sum_{i=0}^N \beta_i x^i$ be an [Adair binding polynomial](adair-binding-polynomial.md) ($N \ge 1$, $\beta_0 = 1$, $\beta_i \ge 0$, $\beta_N > 0$), with all coefficients $\beta_0, \dots, \beta_N$ held fixed while $x$ varies. (When the $\beta_i$ depend on auxiliary parameters such as temperature, effectors, or nucleation weights, all derivatives below are partial derivatives with respect to $x$ at fixed coefficients.)

**Lemma.** For every $x > 0$, $P(x) > 0$ is smooth and

$$
\langle i \rangle(x) = \frac{x\,P'(x)}{P(x)} = \frac{d\ln P(x)}{d\ln x}, \qquad Y(x) = \frac{x}{N}\,\frac{d\ln P(x)}{dx}.
$$

Moreover, $x\,P'(x)/P(x)$ is defined on all of $[0, \infty)$ and equals $\langle i \rangle(0) = 0$ at $x = 0$ (whereas the derivative with respect to $\ln x$ is defined only for $x > 0$).

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Proof depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Proof sketch

With $\beta_0, \dots, \beta_N$ fixed, $P(x) = \sum_{i=0}^N \beta_i x^i \ge 1 > 0$ is a smooth polynomial on $[0, \infty)$, and termwise differentiation gives $x\,P'(x) = \sum_{i=0}^N i\,\beta_i x^i$. Dividing by $P(x)$ yields $x\,P'(x)/P(x) = \sum_{i=0}^N i\,p_i(x) = \langle i \rangle(x)$ for all $x \ge 0$, with value $0$ at $x = 0$. For $x > 0$, writing $u = \ln x$ (so $x = e^u$) and applying the chain rule gives $d\ln P(e^u)/du = e^u P'(e^u)/P(e^u) = x\,P'(x)/P(x)$, and dividing by $N$ gives the formula for $Y(x)$.

## Sources

- D. Sigg, "A linkage analysis toolkit for studying allosteric networks in ion channels", *Journal of General Physiology* 141(1) (2013), 29–60, <https://doi.org/10.1085/jgp.201210859> (PMC3536525): section "Thermodynamics", Eqs. (4), (7)–(8) ($\langle k \rangle = \partial \ln Z / \partial \ln K$), and section "The ligand-binding Hill plot for Scheme 1", Eqs. (18)–(19) ($K Z_K / Z$).
- T. R. Middendorf and R. W. Aldrich, "The structure of binding curves and practical identifiability of equilibrium ligand-binding parameters", *Journal of General Physiology* 149(1) (2017), 121–147, <https://doi.org/10.1085/jgp.201611703> (PMC5217091): section "Introduction", Eq. (1) (binding polynomial), and section "Practical identifiability of parameters for two-site binding curves", Eq. (7) ($\partial v/\partial(\log x) = x\ln(10)\,\partial v/\partial x$, base-10 log).
