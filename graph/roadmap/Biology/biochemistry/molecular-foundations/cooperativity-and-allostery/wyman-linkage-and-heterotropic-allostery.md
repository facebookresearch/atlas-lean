# Wyman linkage reciprocity and heterotropic MWC allostery

For a macromolecule binding two ligands $X$ and $Y$ via a joint binding polynomial $P(x, y)$, cross-sensitivities of mean occupancies obey Wyman's exact reciprocity equal to $\operatorname{Cov}(i_X, i_Y)$, and a heterotropic effector shifts the MWC allosteric constant multiplicatively.

**Setting.** Let a macromolecule bind up to $N_X \ge 1$ molecules of ligand $X$ and $N_Y \ge 1$ molecules of effector $Y$ with nonnegative overall association constants $\beta_{ij} \ge 0$ ($\beta_{00} = 1$) and joint binding polynomial

$$P(x, y) = \sum_{i=0}^{N_X} \sum_{j=0}^{N_Y} \beta_{ij}\, x^i y^j \qquad (x > 0,\ y > 0),$$

inducing species probabilities $p_{ij}(x, y) = \beta_{ij} x^i y^j / P(x, y)$ and mean occupancies $\langle i_X \rangle = x\,\partial_x \ln P$, $\langle i_Y \rangle = y\,\partial_y \ln P$.

**Theorem (Wyman linkage and MWC heterotropic shift).**

1. **Linkage reciprocity:** For every $x > 0$ and $y > 0$,

$$\left(\frac{\partial \langle i_X \rangle}{\partial \ln y}\right)_x = \left(\frac{\partial \langle i_Y \rangle}{\partial \ln x}\right)_y = \frac{\partial^2 \ln P}{\partial \ln x\, \partial \ln y} = \operatorname{Cov}(i_X, i_Y).$$

2. **Heterotropic MWC effector:** In an $n$-site MWC oligomer that also binds an effector $Y$ independently at $m \ge 1$ sites with dissociation constants $K_{R,Y}, K_{T,Y} > 0$ in the $R$ and $T$ conformations, the unnormalized joint partition function factors as

$$Z(\alpha, y) = (1 + \alpha)^n \left(1 + \frac{y}{K_{R,Y}}\right)^m + L (1 + c\alpha)^n \left(1 + \frac{y}{K_{T,Y}}\right)^m,$$

so at fixed $y \ge 0$ the $X$-binding curve has the exact single-ligand MWC form with effective allosteric constant

$$L_{\mathrm{eff}}(y) = L \left(\frac{1 + y / K_{T,Y}}{1 + y / K_{R,Y}}\right)^m.$$

For every $y > 0$, an effector preferring $R$ ($K_{R,Y} < K_{T,Y}$) strictly lowers $L_{\mathrm{eff}}(y) < L$ (allosteric activator), whereas one preferring $T$ ($K_{T,Y} < K_{R,Y}$) strictly raises $L_{\mathrm{eff}}(y) > L$ (allosteric inhibitor).

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)
- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md)
- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)

## Proof depends on

- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md)
- [Monod–Wyman–Changeux concerted allosteric model](mwc-concerted-allosteric-model.md)

## Sources

- J. Wyman, "Linked Functions and Reciprocal Effects in Hemoglobin: A Second Look", *Advances in Protein Chemistry* 19 (1964), 223–286, Sec. II. <https://doi.org/10.1016/S0065-3233(08)60190-4>
- J. Monod, J. Wyman, and J.-P. Changeux, "On the nature of allosteric transitions: A plausible model", *Journal of Molecular Biology* 12(1) (1965), 88–118, Sec. III (heterotropic effects). <https://doi.org/10.1016/S0022-2836(65)80285-6>
