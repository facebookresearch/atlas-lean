# Accumulation limit of sodium–glucose cotransport

A cotransporter that carries $n$ sodium ions inward with each glucose has no net driving force when the glucose concentration ratio inside to outside equals $([\mathrm{Na^+}]_{\mathrm o}/[\mathrm{Na^+}]_{\mathrm i})^{n}e^{-nF\Delta\phi/(RT)}$, where $\Delta\phi$ is the inside potential minus the outside potential; that limit is the $n$-th power of the limit for one sodium ion, and the same relation gives the reversal potential.

**Setting.** A membrane separates an outside (o) from an inside (i). The glucose concentrations $g_{\mathrm o},g_{\mathrm i}>0$ and the sodium-ion concentrations $s_{\mathrm o},s_{\mathrm i}>0$ are in the same unit; $\Delta\phi=\phi_{\mathrm i}-\phi_{\mathrm o}$ is any real number; $R,F,T>0$ are the gas constant, the Faraday constant and the absolute temperature; and $n\ge1$ is an integer, the number of sodium ions per glucose. Solutions are ideal, so activities are replaced by concentrations, and glucose is uncharged. One transport cycle carries one glucose and $n$ sodium ions from the outside to the inside. The electrochemical potential of an ion of valence $z$ is the [molar electrochemical potential](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md) $\tilde\mu=\mu_0+RT\ln c+zF\phi$, with the same standard value on both sides; for glucose $z=0$ and for sodium $z=+1$. The *free-energy change of one cycle* is

$$
\Delta G=RT\ln\frac{g_{\mathrm i}}{g_{\mathrm o}}+n\Big(RT\ln\frac{s_{\mathrm i}}{s_{\mathrm o}}+F\Delta\phi\Big).
$$

**Statement.** Put

$$
A_n=\Big(\frac{s_{\mathrm o}}{s_{\mathrm i}}\Big)^{n}e^{-nF\Delta\phi/(RT)}.
$$

1. $\Delta G=0$ exactly when $g_{\mathrm i}/g_{\mathrm o}=A_n$. Also $\Delta G<0$ exactly when $g_{\mathrm i}/g_{\mathrm o}<A_n$ and $\Delta G>0$ exactly when $g_{\mathrm i}/g_{\mathrm o}>A_n$.
2. $A_n=(A_1)^n$. If $A_1>1$ then $A_n$ increases strictly with $n$; if $A_1=1$ then $A_n=1$ for every $n$; if $A_1<1$ then $A_n$ decreases strictly with $n$. Moreover $A_1>1$ exactly when the electrochemical potential of sodium is lower inside than outside, $RT\ln(s_{\mathrm i}/s_{\mathrm o})+F\Delta\phi<0$.
3. At fixed concentrations, $\Delta G=0$ at the potential

    $$
    V_{\mathrm r}=\frac{RT}{nF}\Big[\ln\frac{g_{\mathrm o}}{g_{\mathrm i}}+n\ln\frac{s_{\mathrm o}}{s_{\mathrm i}}\Big].
    $$

4. With $s_{\mathrm o}$, $s_{\mathrm i}$ and $g_{\mathrm i}$ held fixed and $g_{\mathrm o}$ varied, $V_{\mathrm r}$ is an affine function of $\ln g_{\mathrm o}$ with slope $RT/(nF)$, so $n=RT/(F\cdot\text{slope})$.

## Context

Epithelial and membrane transport. The first source measured sodium-to-glucose coupling ratios of 1 for human SGLT2 and 2 for human SGLT1 at 37 °C, from reversal potentials with the relation of item 1 in the form of item 3, and a review gives the same two ratios. The page states only the zero-driving-force relation for a transporter with a given $n$. It gives no concentrations or potentials for a cell, and says nothing about rates, about the kinetic cycle, or about the other transporters that move glucose or sodium across a cell; the concentration ratio a cell actually keeps is not given by this relation alone. Items 1–4 are computed here from the electrochemical potentials; they are not quoted from the sources.

## Depends on

- [Molar electrochemical potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md)

## Proof depends on

- [Molar electrochemical potential of an ion species](../../../mathematical-neuroscience/nernst-potential-and-the-steady-state-cable-equa/electrochemical-potential.md)

## Expansion

*Source status.* The first source prints $[\mathrm S]_{\mathrm i}/[\mathrm S]_{\mathrm o}=([\mathrm{Na}]_{\mathrm o}/[\mathrm{Na}]_{\mathrm i})^{n}e^{-nV_{\mathrm r}F/(RT)}$, with $V_{\mathrm r}$ the reversal potential, at which the sugar-induced current is zero, and the equivalent expression for $V_{\mathrm r}$ in item 3, and uses the slope of $V_{\mathrm r}$ against $\ln[\mathrm S]_{\mathrm o}$ to estimate $n$ as in item 4. The page derives the same relation from the electrochemical potentials, with $\Delta\phi$ the inside potential minus the outside potential, which is the sign the first source's formula has. The review's table gives the coupling ratios 2 for SGLT1 and 1 for SGLT2.

*Derivation.* The cycle moves one glucose, with chemical-potential change $RT\ln(g_{\mathrm i}/g_{\mathrm o})$, and $n$ sodium ions, each with electrochemical-potential change $RT\ln(s_{\mathrm i}/s_{\mathrm o})+F\Delta\phi$; adding them gives $\Delta G$. Item 1: $\Delta G=RT\big[\ln(g_{\mathrm i}/g_{\mathrm o})-\ln A_n\big]$, because $\ln A_n=n\ln(s_{\mathrm o}/s_{\mathrm i})-nF\Delta\phi/(RT)$, and $RT>0$. Item 2: $A_n=(A_1)^n$ from the definition; for real $A_1>0$, the powers of $A_1$ increase strictly if $A_1>1$, are constant if $A_1=1$ and decrease strictly if $A_1<1$; and $\ln A_1=-\big(RT\ln(s_{\mathrm i}/s_{\mathrm o})+F\Delta\phi\big)/(RT)$, which is positive exactly when that sodium term is negative. Item 3: solve $\Delta G=0$ for $\Delta\phi$. Item 4: item 3 is $V_{\mathrm r}=\frac{RT}{nF}\ln g_{\mathrm o}+\text{const}$.

## Sources

- C. S. Hummel, C. Lu, D. D. F. Loo, B. A. Hirayama, A. A. Voss and E. M. Wright, "Glucose transport by human renal Na⁺/D-glucose cotransporters SGLT1 and SGLT2", *American Journal of Physiology – Cell Physiology* 300(1) (2011), C14–C21, <https://doi.org/10.1152/ajpcell.00388.2010>; free full text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3023189/>, abstract (coupling ratios 1 for hSGLT2 and 2 for hSGLT1 at 37 °C) and Methods, "Determination of stoichiometry" (the Gibbs free-energy relation and the reversal potential).
- E. M. Wright, "SGLT2 Inhibitors: Physiology and Pharmacology", *Kidney360* 2(12) (2021), 2027–2037, <https://doi.org/10.34067/KID.0002772021>; free full text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC8986039/>, section "SGLT Biology" and Table 1 (Na⁺/glucose coupling 1 for SGLT2 and 2 for SGLT1).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 8, "Introduction to Metabolism and Glycolysis", Section IV.B, "Sodium- and ATP-dependent cotransport of glucose".
