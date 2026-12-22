# Two-state folding chevron kinetics and mutational phi-value

In a two-state folding mechanism $U \rightleftharpoons N$ with exponential denaturant dependence of the folding and unfolding rate constants, the log observed relaxation rate forms a rounded V-shaped chevron curve with linear arms, and the mutational $\phi$-value measures transition-state perturbation relative to equilibrium stability change.

**Definition.** Consider a reversible two-state folding transition between unfolded ($U$) and native ($N$) conformations with positive rate constants $k_f([D]) > 0$ and $k_u([D]) > 0$ at chemical denaturant concentration $[D] \ge 0$ and temperature $T > 0$ (gas constant $R > 0$).

1. **Observed relaxation rate:** The single-exponential relaxation rate of the linear ODE $\dot{p}_N = k_f(1 - p_N) - k_u p_N$ is

$$k_{\mathrm{obs}}([D]) = k_f([D]) + k_u([D]).$$

2. **Linear chevron kinetics:** Under linear free-energy dependence on denaturant with slopes $m_f > 0$ and $m_u > 0$,

$$\ln k_f([D]) = \ln k_f^0 - \frac{m_f}{R T} [D], \qquad \ln k_u([D]) = \ln k_u^0 + \frac{m_u}{R T} [D],$$

where $k_f^0 = k_f(0) > 0$ and $k_u^0 = k_u(0) > 0$.

*Remark:* By detailed balance, $K_U([D]) = k_u([D]) / k_f([D])$ gives $\Delta G_U([D]) = -R T \ln K_U([D])$, which equals $\Delta G_U^0 - m_{\mathrm{eq}} [D]$ with $m_{\mathrm{eq}} = m_f + m_u$.

3. **Mutational $\phi$-value:** Comparing a mutant (mut) to wild type (wt) at a common denaturant concentration $[D]$ (conventionally $[D] = 0$) with equilibrium stability change and folding activation change

$$\Delta\Delta G_{\mathrm{eq}} = \Delta G_U^{\mathrm{wt}} - \Delta G_U^{\mathrm{mut}} \ne 0, \qquad \Delta\Delta G^\ddagger = R T \ln\!\left(\frac{k_f^{\mathrm{wt}}}{k_f^{\mathrm{mut}}}\right),$$

the **folding $\phi$-value** is

$$\phi_f = \frac{\Delta\Delta G^\ddagger}{\Delta\Delta G_{\mathrm{eq}}}.$$

The ratio $\phi_f$ is undefined when $\Delta\Delta G_{\mathrm{eq}} = 0$.

## Depends on

- [Linear extrapolation of chemical denaturation](../../biochemistry/protein-structure-and-function/folding-and-hybridization-thermodynamics/linear-extrapolation-of-chemical-denaturation.md)
- [Two-state unfolding and the van't Hoff slope](../../biochemistry/protein-structure-and-function/folding-and-hybridization-thermodynamics/two-state-unfolding-and-the-van-t-hoff-slope.md)

## Proof depends on

None.

## Sources

- A. R. Fersht, A. Matouschek, and L. Serrano, "The folding of an enzyme. I. Theory of protein engineering analysis of stability and pathway of protein folding", *Journal of Molecular Biology* 224(3) (1992), 771–782, Sec. "Theory of protein engineering analysis". <https://doi.org/10.1016/0022-2836(92)90561-W>
