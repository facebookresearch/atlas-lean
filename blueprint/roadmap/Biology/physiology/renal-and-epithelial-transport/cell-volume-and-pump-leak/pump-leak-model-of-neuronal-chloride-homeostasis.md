# Pump–leak model of neuronal chloride homeostasis with a potassium–chloride cotransporter

A single-compartment model of a cylindrical neuron of volume $w$ in a bath of fixed composition. The permeant ions are
$\mathrm{Na}^+$, $\mathrm{K}^+$ and $\mathrm{Cl}^-$; this page restricts their intracellular and bath concentrations to positive values, including $[\mathrm{Na}^+]_o > 0$, so the pump ratio and Nernst potentials are defined. The cell also holds impermeant anions $X$ of mean charge $z$ at
concentration $[X]_i$. Let $A_m$ be the ratio of membrane area to cell volume, $C_m$ the specific capacitance, $F$ Faraday's
constant and $E_{\mathrm{ion}}$ the Nernst potentials. This page also requires $w,C_m,A_m,F,R,T>0$ and a positive radius wherever $H_p$ is evaluated; these are domain restrictions, not an asserted volume closure. The membrane potential follows the charge-difference formula

$$V_m = \frac{F\,\bigl([\mathrm{Na}^+]_i + [\mathrm{K}^+]_i - [\mathrm{Cl}^-]_i + z\,[X]_i\bigr)}{C_m A_m} .$$

The pump rate depends on the sodium gradient, $J_p = P\,\bigl([\mathrm{Na}^+]_i/[\mathrm{Na}^+]_o\bigr)^3$, and the
cotransporter flux is $J_{KCC2} = g_{KCC2}\,(E_{\mathrm{K}} - E_{\mathrm{Cl}})$. With Ohmic leak conductances
$g_{\mathrm{Na}}, g_{\mathrm{K}}, g_{\mathrm{Cl}}$,

$$\frac{d[\mathrm{Na}^+]_i}{dt} = -\frac{A_m}{F}\Bigl(g_{\mathrm{Na}}(V_m - E_{\mathrm{Na}}) + 3J_p\Bigr) - \frac{1}{w}\frac{dw}{dt}[\mathrm{Na}^+]_i,$$

$$\frac{d[\mathrm{K}^+]_i}{dt} = -\frac{A_m}{F}\Bigl(g_{\mathrm{K}}(V_m - E_{\mathrm{K}}) - 2J_p - J_{KCC2}\Bigr) - \frac{1}{w}\frac{dw}{dt}[\mathrm{K}^+]_i,$$

$$\frac{d[\mathrm{Cl}^-]_i}{dt} = \frac{A_m}{F}\Bigl(g_{\mathrm{Cl}}(V_m - E_{\mathrm{Cl}}) + J_{KCC2}\Bigr) - \frac{1}{w}\frac{dw}{dt}[\mathrm{Cl}^-]_i .$$

Water follows the osmotic difference between the intracellular and extracellular osmolarities $\Pi_i$ and $\Pi_o$,

$$\frac{dw}{dt} = v_w\, p_w\, SA\,(\Pi_i - \Pi_o),$$

with partial molar volume $v_w$, osmotic permeability $p_w$ and surface area $SA$. In the variant with an elastic
membrane, the cell has resting radius $r_a$ and membrane spring constant $k_m$, and the hydrostatic pressure
$H_p = 4\pi k_m (1 - r_a/r)$ for $r > r_a$ (and $0$ otherwise) enters as
$dw/dt = v_w p_w SA\,(\Pi_i - \Pi_o - H_p/(RT))$.

**Not a closed model.** These equations are not a closed system as stated. Neither this page nor the source text read
here defines:
- the osmolarities $\Pi_i$ and $\Pi_o$;
- how $[X]_i$ depends on the volume $w$;
- the surface area $SA$, the ratio $A_m$ and the radius $r$ as functions of $w$ for the cylindrical cell.

These are given inputs here, and no closure is supplied.

## Depends on

None.

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the article's original JATS. It uses display equations
(1)–(9), including the unnumbered water-flux equation, read as MathML trees, and the Materials and methods text: the
cylindrical cell, $A_m$ as the ratio of surface area to volume, the mean impermeant charge, and the resting radius with
a Hooke's-law membrane tension.

The source states an analytical steady-state solution in its supplementary file, which was not read; it is not stated
here. Its results on transporter and impermeant-anion effects, and its multi-compartment electrodiffusion model, are
simulations.

## Sources

- K. M. Düsterwald, C. B. Currin, R. J. Burman, C. J. Akerman, A. R. Kay and J. V. Raimondo, "Biophysical models
  reveal the relative importance of transporter proteins and impermeant anions in chloride homeostasis", *eLife* 7,
  e39575 (2018), <https://doi.org/10.7554/eLife.39575>. The page uses the PubMed Central version PMC6200395: original
  JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (299,993 bytes, sha256
  838494a246435a6532d8c00b1103f9ca962b58940cb07be2dfd211e7a6ebfb2d), Materials and methods, single-compartment model,
  Eqs. (1)–(9).
