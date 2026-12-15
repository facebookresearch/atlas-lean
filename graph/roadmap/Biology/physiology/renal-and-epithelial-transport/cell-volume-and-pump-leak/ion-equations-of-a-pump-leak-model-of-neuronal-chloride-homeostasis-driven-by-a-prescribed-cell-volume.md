# Ion equations of a pump–leak model of neuronal chloride homeostasis, driven by a prescribed cell volume

The equations for the intracellular sodium, potassium and chloride concentrations of a single-compartment pump–leak
model of a neuron with a sodium–potassium pump and a potassium–chloride cotransporter, in a bath of fixed composition,
when the cell volume, the membrane area-to-volume ratio and the impermeant-anion concentration are given functions of
time. The coupled volume dynamics of the source's full model are not part of this page.

**Inputs, constants and standing hypotheses (page restrictions).**
- The valences are $z_{\mathrm{Na}} = z_{\mathrm{K}} = 1$ and $z_{\mathrm{Cl}} = -1$, and the impermeant anions $X$ have mean
  intracellular charge $z$, a real constant.
- The cell volume $w(t) > 0$ is a given continuously differentiable function, and the ratio $A_m(t) > 0$ of membrane
  area to cell volume and the impermeant-anion concentration $[X]_i(t)$ are given continuous functions.
- The bath concentrations $[\mathrm{Na}^+]_o, [\mathrm{K}^+]_o, [\mathrm{Cl}^-]_o$ are positive constants; the specific
  capacitance $C_m$, Faraday's constant $F$, the gas constant $R$, the temperature $T$, the pump-rate constant $P$ and
  the conductances $g_{\mathrm{Na}}, g_{\mathrm{K}}, g_{\mathrm{Cl}}, g_{KCC2}$ are positive constants.
- The initial intracellular concentrations $[\mathrm{Na}^+]_i(t_0), [\mathrm{K}^+]_i(t_0), [\mathrm{Cl}^-]_i(t_0)$ are
  positive, and solutions are considered while the intracellular concentrations stay positive, so that the Nernst
  potentials are defined.

The Nernst potentials are $E_{\mathrm{ion}} = \frac{RT}{z_{\mathrm{ion}} F}\ln\bigl([\mathrm{ion}]_o/[\mathrm{ion}]_i\bigr)$. The
membrane potential follows the charge-difference formula

$$V_m = \frac{F\,\bigl([\mathrm{Na}^+]_i + [\mathrm{K}^+]_i - [\mathrm{Cl}^-]_i + z\,[X]_i\bigr)}{C_m A_m} .$$

The pump rate depends on the sodium gradient, $J_p = P\,\bigl([\mathrm{Na}^+]_i/[\mathrm{Na}^+]_o\bigr)^3$, and the
cotransporter flux is $J_{KCC2} = g_{KCC2}\,(E_{\mathrm{K}} - E_{\mathrm{Cl}})$. With Ohmic leaks,

$$\frac{d[\mathrm{Na}^+]_i}{dt} = -\frac{A_m}{F}\Bigl(g_{\mathrm{Na}}(V_m - E_{\mathrm{Na}}) + 3J_p\Bigr) - \frac{1}{w}\frac{dw}{dt}[\mathrm{Na}^+]_i,$$

$$\frac{d[\mathrm{K}^+]_i}{dt} = -\frac{A_m}{F}\Bigl(g_{\mathrm{K}}(V_m - E_{\mathrm{K}}) - 2J_p - J_{KCC2}\Bigr) - \frac{1}{w}\frac{dw}{dt}[\mathrm{K}^+]_i,$$

$$\frac{d[\mathrm{Cl}^-]_i}{dt} = \frac{A_m}{F}\Bigl(g_{\mathrm{Cl}}(V_m - E_{\mathrm{Cl}}) + J_{KCC2}\Bigr) - \frac{1}{w}\frac{dw}{dt}[\mathrm{Cl}^-]_i .$$

## Expansion

Statement prerequisites:

- [Nernst potential of an ion species](../../../mathematical-neuroscience/membranes-excitability-and-single-neurons/nernst-potential-and-the-steady-state-cable-equa/nernst-potential.md), restricted here to positive concentrations and nonzero valences

## Context

The equations are the source's single-compartment Eqs. (1)–(6), with its Materials and methods text: the permeant ions
with their usual charges, the cylindrical cell, $A_m$ as the ratio of surface area to volume, and the mean impermeant
charge. In the source the cell volume is not prescribed but evolves by an osmotic water flux, whose osmolarities the
source names without giving formulas for them; that coupling is not stated here, and $w$, $A_m$ and $[X]_i$ are inputs.
The source's analytical steady-state solution, given in its supplementary file, is not stated here. Its results on
transporter and impermeant-anion effects, and its multi-compartment electrodiffusion model, are simulations.

## Sources

- K. M. Düsterwald, C. B. Currin, R. J. Burman, C. J. Akerman, A. R. Kay and J. V. Raimondo, "Biophysical models
  reveal the relative importance of transporter proteins and impermeant anions in chloride homeostasis", *eLife* 7,
  e39575 (2018), <https://doi.org/10.7554/eLife.39575>; edition used: the published article as deposited in PubMed Central,
  PMC6200395: Materials and methods, single-compartment model, Eqs. (1)–(6).
