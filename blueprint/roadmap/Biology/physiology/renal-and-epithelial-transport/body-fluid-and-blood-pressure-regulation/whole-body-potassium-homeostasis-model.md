# Whole-body potassium homeostasis model with aldosterone, insulin and gut feedforward control

A compartment model of the potassium amounts in the gut and hepatoportal circulation ($M_{\mathrm{gut}}$), plasma
($M_{\mathrm{pl}}$), interstitial fluid ($M_{\mathrm{int}}$) and intracellular fluid ($M_{\mathrm{IC}}$), and of the
normalized aldosterone level $N_{al}$. Concentrations are amounts over the fixed positive volumes, $K_{\mathrm{pl}} = M_{\mathrm{pl}}/V_{\mathrm{pl}}$,
$K_{\mathrm{int}} = M_{\mathrm{int}}/V_{\mathrm{int}}$ and $K_{\mathrm{IC}} = M_{\mathrm{IC}}/V_{\mathrm{IC}}$. Potassium intake
$\Phi_{\mathrm{in}}(t)$ is a given input.

**Internal balance.**

$$\frac{dM_{\mathrm{gut}}}{dt} = 0.9\,\Phi_{\mathrm{in}} - k_{\mathrm{gut}} M_{\mathrm{gut}}, \qquad
\frac{dM_{\mathrm{pl}}}{dt} = k_{\mathrm{gut}} M_{\mathrm{gut}} - \Phi_{ECF} - \Phi_{uK},$$

$$\frac{dM_{\mathrm{int}}}{dt} = \Phi_{ECF} - \Phi_{EC \to IC} + \Phi_{IC \to EC}, \qquad
\frac{dM_{\mathrm{IC}}}{dt} = \Phi_{EC \to IC} - \Phi_{IC \to EC},$$

with plasma–interstitial diffusion $\Phi_{ECF} = P_{ECF}(K_{\mathrm{pl}} - K_{\mathrm{int}})$, pump uptake into cells
$\Phi_{EC \to IC} = \rho_{al}\,\rho_{\mathrm{ins}}\, V_{\max} K_{\mathrm{int}}/(K_m + K_{\mathrm{int}})$, stated on $K_{\mathrm{int}}\ge0$ with $K_m>0$ as page restrictions (no invariance of this state domain is asserted), and leak out of cells
$\Phi_{IC \to EC} = P_{\mathrm{trans}}(K_{\mathrm{IC}} - K_{\mathrm{int}})$.

**Renal handling.** The filtered load is $\Phi_{\mathrm{fil}} = \Phi_{GFR}\, K_{\mathrm{pl}}$, with a fixed filtration rate
$\Phi_{GFR}$. The proximal segment reabsorbs $92\%$ of it, so the macula densa flow is $\Phi_{md} = 0.08\,\Phi_{\mathrm{fil}}$.
The distal tubule secretes $\Phi_{dt} = \Phi_{dt}^{eq}\, \gamma_{al}\, \gamma_{\mathrm{in}}$, giving outflow
$\Phi_{dtK} = \Phi_{md} + \Phi_{dt}$. The collecting duct secretes $\Phi_{cd} = \Phi_{cd}^{eq}\, \lambda_{al}$ and reabsorbs
$A_{cd}\, \Phi_{dtK}$, so that

$$\Phi_{uK} = \Phi_{dtK} + \Phi_{cd} - A_{cd}\, \Phi_{dtK} .$$

**Controls.** The aldosterone concentration is $C_{al} = 85\,\mathrm{ng/L} \times N_{al}$, with

$$\frac{dN_{al}}{dt} = \frac{1}{T_{al}}\bigl(N_{als} - N_{al}\bigr), \qquad
N_{als} = \max\Bigl(0,\ \frac{K_{ECF}/C_{\mathrm{Na}}}{0.00972} - 2\Bigr),$$

where $K_{ECF} = (M_{\mathrm{pl}} + M_{\mathrm{int}})/(V_{\mathrm{pl}} + V_{\mathrm{int}})$ and $C_{\mathrm{Na}} = 144$ mEq/L.
Aldosterone acts through

$$\rho_{al} = \frac{66.4 + 0.273\, C_{al}}{89.6050}, \qquad \gamma_{al} = A_{dt}\, C_{al}^{B_{dt}}, \qquad
\lambda_{al} = A_{cdS}\, C_{al}^{B_{cdS}},$$

with $C_{al}$ in ng/L. Here $T_{al} > 0$ (60 min in the source) and $N_{al}(0) \ge 0$, so $N_{al} \ge 0$ for all time, and
hence $C_{al} \ge 0$ (derived, since $N_{als} \ge 0$). The exponents $B_{dt}, B_{cdS} > 0$ (0.238 and 0.411 in the source)
make the power laws defined at $C_{al} = 0$; the constants 66.4 and 89.6050 carry units of nmol per mg protein per hour. Insulin $C_{\mathrm{ins}}(t) > 0$
is a prescribed piecewise linear meal profile, positive where its logarithm is taken; this page also requires $\beta_{\mathrm{ins}}>0$ for its logarithm. Insulin acts on the pump through the sigmoid

$$\rho_{\mathrm{ins}} = \max\Bigl(1,\ \frac{A_{\mathrm{ins}}}{1 + e^{-\alpha_{\mathrm{ins}}(\log(C_{\mathrm{ins}}/1000) - \log \beta_{\mathrm{ins}})}} + B_{\mathrm{ins}}\Bigr) .$$

The gut feedforward signal is $\gamma_{\mathrm{in}} = \max\bigl(1,\ A_{\mathrm{in}}(M_{\mathrm{gut}} - M_{\mathrm{gut}}^{ss}) + 1\bigr)$,
where $M_{\mathrm{gut}}^{ss} = 0.9\,\Phi_{\mathrm{in}}^{ss}/k_{\mathrm{gut}}$, with $k_{\mathrm{gut}} > 0$, is the gut steady state for constant intake
$\Phi_{\mathrm{in}}^{ss}$. The variant with muscle–kidney cross talk multiplies one of $\Phi_{dt}$, $\Phi_{cd}$ or the
collecting-duct reabsorption by $\omega = \max\bigl(0,\ m(K_{\mathrm{IC}} - K_{\mathrm{IC}}^{\mathrm{base}}) + 1\bigr)$, with
$m = 0.1$, $0.1$ or $-0.1$ respectively.

## Depends on

- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md), for the pump uptake

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the article's original JATS. It uses display equations
(1)–(31), read as MathML trees, the Materials and methods text and Table 1 (the values of $T_{al}$ and $B$ quoted above): the fixed filtration rate, the 92% proximal
reabsorption, the definitions of $K_{ECF}$ and $C_{\mathrm{Na}} = 144$ mEq/L, and the choice of $\Phi_{dt}^{eq}$. The
nonnegativity of $C_{al}$ follows from $N_{als} \ge 0$ (derived). The positivity of $C_{\mathrm{ins}}$ is this page's
restriction.

The fitted constants are tabulated in the source, and $\Phi_{dt}^{eq}$ is chosen so that urinary excretion is
$0.9\,\Phi_{\mathrm{in}}^{ss}$ at steady state. Responses to meals, loading and depletion, and the roles of the
individual controls, are simulation results and are not stated here.

## Sources

- M. M. Stadt, J. Leete, S. Devinyak and A. T. Layton, "A mathematical model of potassium homeostasis: effect of
  feedforward and feedback controls", *PLoS Computational Biology* 18(12), e1010607 (2022),
  <https://doi.org/10.1371/journal.pcbi.1010607>. The page uses the PubMed Central version PMC9812337: original JATS XML
  retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count) (261,094 bytes, sha256
  414247d5fca2b51a816a75e8c0c490761f11b89ca49195599b14041d39dfff78), Materials and methods, Eqs. (1)–(31).
