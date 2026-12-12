# Beer–Lambert law and additivity of absorbance

For monochromatic light passing through a dilute absorbing solution, the decadic absorbance $A = -\log_{10}(P_T / P_0)$ is proportional to path length and concentration, $A = \varepsilon b C$, and the absorbances of independently absorbing species add: $A_{\mathrm{mix}} = b \sum_{i=1}^n \varepsilon_i C_i$.

**Single-species Beer–Lambert model.** Consider monochromatic radiation of incident power $P_0 > 0$ passing through a homogeneous, isotropic sample of path length $b \ge 0$ containing an absorbing species at molar concentration $C \ge 0$ with molar absorptivity $\varepsilon \ge 0$, yielding blank-corrected transmitted power $P_T > 0$. Define the **transmittance** $T = P_T / P_0$, **decadic absorbance** $A = -\log_{10} T$, and **napierian optical depth** $\tau = \varepsilon b C \ln 10$ (napierian absorbance $A_e = \ln(P_0 / P_T) = A \ln 10$). Under the **Beer–Lambert law**,

$$
A = -\log_{10}\frac{P_T}{P_0} = \varepsilon b C, \qquad P_T = P_0\,10^{-\varepsilon b C} = P_0\,e^{-\tau}.
$$

**Independent multicomponent mixture.** For a mixture of $n \ge 1$ independently absorbing species at concentrations $C_1, \dots, C_n \ge 0$ with fixed molar absorptivities $\varepsilon_1, \dots, \varepsilon_n \ge 0$ and species optical depths $\tau_i = \varepsilon_i b C_i \ln 10$, independent attenuation gives multiplicative transmittance and additive absorbance:

$$
\frac{P_T}{P_0} = \prod_{i=1}^n 10^{-\varepsilon_i b C_i} = \exp\left(-\sum_{i=1}^n \tau_i\right), \qquad A_{\mathrm{mix}} = \sum_{i=1}^n \varepsilon_i b C_i.
$$

**Model scope.** The Beer–Lambert proportionality is a limiting empirical model requiring: a collimated monochromatic beam (narrow measurement bandwidth relative to spectral linewidths); low incident radiant power; negligible scattering, multiphoton processes, excited-state populations, and photochemical reactions; no concentration- or pressure-dependent aggregation; and dilute analyte concentration so $\varepsilon$ stays constant. When absorbing species participate in a concentration-dependent chemical equilibrium, absorbance remains additive over the actual species concentrations, and is linear in total analytical concentration whenever the concentration-averaged absorptivity stays constant (for example, under fixed speciation or equal absorptivities across interconverting species). The coherent SI unit of molar decadic absorptivity is $\mathrm{m}^2\,\mathrm{mol}^{-1}$, with $1\,\mathrm{M}^{-1}\,\mathrm{cm}^{-1}$ equal to $0.1\,\mathrm{m}^2\,\mathrm{mol}^{-1}$ ($1\,\mathrm{M} = 1\,\mathrm{mol}\,\mathrm{dm}^{-3}$).

## Depends on

- [Molarity of a solution](../../../../Chemistry/solutions-and-aqueous-equilibria/concentration-units-of-solutions/molarity.md)

## Proof depends on

- [Beer–Lambert transmission multiplies across finitely many layers](../../../../EarthScience/atmosphere-and-climate/optical-depth-and-transmission/transmission-mul-layers.md)

## Sources

- D. Harvey, *Instrumental Analysis* (textbook lecture notes, page modified 2023-02-22), Section 13.2 "Beer's Law" (<https://chem.libretexts.org/Bookshelves/Analytical_Chemistry/Instrumental_Analysis_%28LibreTexts%29/13:_Introduction_to_Ultraviolet_Visible_Absorption_Spectrometry/13.02:_Beer's_Law>): subsections "Absorbance and Concentration" (Eqs. BL1–BL3, $A = -\log_{10}(P_T / P_0) = \varepsilon b C$), "Beer's Law and Multicomponent Samples" (Eq. BL4, $A_{\mathrm{mix}} = \sum_i \varepsilon_i b C_i$), and "Limitations to Beer's Law" (fundamental, chemical Eqs. BL5–BL8, and instrumental limitations).
- S. E. Braslavsky, "Glossary of terms used in photochemistry, 3rd edition (IUPAC Recommendations 2006)", *Pure and Applied Chemistry* 79(3) (2007), 293–465, <https://doi.org/10.1351/pac200779030293>: entries "Beer–Lambert law" (p. 307, Notes 1–2: beam/medium conditions, aggregation, spectral bandwidth, SI units) and "Lambert law" (p. 361, Note: low-power and negligible-scattering/nonlinear-process conditions).
