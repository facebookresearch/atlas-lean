# Whole-body potassium homeostasis model with aldosterone feedback, gut feedforward and a prescribed insulin effect

A compartment model of the potassium amounts in the gut and hepatoportal circulation ($M_{\mathrm{gut}}$), plasma
($M_{\mathrm{pl}}$), interstitial fluid ($M_{\mathrm{int}}$) and intracellular fluid ($M_{\mathrm{IC}}$), and of the
normalized aldosterone level $N_{al}$, driven by a given potassium intake $\Phi_{\mathrm{in}}(t)$ and a given insulin
factor $\rho_{\mathrm{ins}}(t)$ on the cellular uptake. Concentrations are amounts over fixed volumes,
$K_{\mathrm{pl}} = M_{\mathrm{pl}}/V_{\mathrm{pl}}$, $K_{\mathrm{int}} = M_{\mathrm{int}}/V_{\mathrm{int}}$ and
$K_{\mathrm{IC}} = M_{\mathrm{IC}}/V_{\mathrm{IC}}$.

**Inputs and standing hypotheses (page restrictions).**
- $\Phi_{\mathrm{in}}$ is a given nonnegative piecewise continuous function of $t$, and $\rho_{\mathrm{ins}}$ a given positive
  piecewise continuous function of $t$.
- All constants are finite real numbers. The volumes $V_{\mathrm{pl}}, V_{\mathrm{int}}, V_{\mathrm{IC}}$ and $k_{\mathrm{gut}},
  P_{ECF}, P_{\mathrm{trans}}, V_{\max}, K_m, \Phi_{GFR}, T_{al}, A_{dt}, A_{cdS}, B_{dt}, B_{cdS}$ are positive;
  $\Phi_{dt}^{eq}, \Phi_{cd}^{eq} \ge 0$; $A_{cd}$ and $A_{\mathrm{in}}$ are real; the reference intake
  $\Phi_{\mathrm{in}}^{ss} \ge 0$ and, in the cross-talk variants, the baseline $K_{\mathrm{IC}}^{\mathrm{base}}$ are given
  constants.
- The vector field and its flows are defined for every state: for $N_{al} < 0$ the powers $C_{al}^{B_{dt}}$ and
  $C_{al}^{B_{cdS}}$ take the values of the real power function `Real.rpow`, and the uptake term's division by
  $K_m + K_{\mathrm{int}}$ gives $0$ when that sum is $0$. A solution is a continuous trajectory that stays in
  $K_{\mathrm{int}} \ge 0$ and $N_{al} \ge 0$ for $t \ge 0$ and satisfies the balances below at every $t > 0$ where both inputs
  are continuous. No invariance of this state domain is asserted.

**Internal balance.**

$$\frac{dM_{\mathrm{gut}}}{dt} = 0.9\,\Phi_{\mathrm{in}} - k_{\mathrm{gut}} M_{\mathrm{gut}}, \qquad
\frac{dM_{\mathrm{pl}}}{dt} = k_{\mathrm{gut}} M_{\mathrm{gut}} - \Phi_{ECF} - \Phi_{uK},$$

$$\frac{dM_{\mathrm{int}}}{dt} = \Phi_{ECF} - \Phi_{EC \to IC} + \Phi_{IC \to EC}, \qquad
\frac{dM_{\mathrm{IC}}}{dt} = \Phi_{EC \to IC} - \Phi_{IC \to EC},$$

with plasma–interstitial diffusion $\Phi_{ECF} = P_{ECF}(K_{\mathrm{pl}} - K_{\mathrm{int}})$, pump uptake into cells
$\Phi_{EC \to IC} = \rho_{al}\,\rho_{\mathrm{ins}}\, V_{\max} K_{\mathrm{int}}/(K_m + K_{\mathrm{int}})$, and leak out of cells
$\Phi_{IC \to EC} = P_{\mathrm{trans}}(K_{\mathrm{IC}} - K_{\mathrm{int}})$.

**Renal handling.** The filtered load is $\Phi_{\mathrm{fil}} = \Phi_{GFR}\, K_{\mathrm{pl}}$. The proximal segment reabsorbs
$0.92\,\Phi_{\mathrm{fil}}$, and the macula densa flow is $\Phi_{md} = \Phi_{\mathrm{fil}} - 0.92\,\Phi_{\mathrm{fil}}$. The distal
tubule secretes $\Phi_{dt} = \Phi_{dt}^{eq}\, \gamma_{al}\, \gamma_{\mathrm{in}}$, giving outflow
$\Phi_{dtK} = \Phi_{md} + \Phi_{dt}$. The collecting duct secretes $\Phi_{cd} = \Phi_{cd}^{eq}\, \lambda_{al}$ and reabsorbs
$\Phi_{cdR} = A_{cd}\, \Phi_{dtK}$, so that

$$\Phi_{uK} = \Phi_{dtK} + \Phi_{cd} - \Phi_{cdR} .$$

**Controls.** The aldosterone concentration (ng/L) is $C_{al} = 85\, N_{al}$, with

$$\frac{dN_{al}}{dt} = \frac{1}{T_{al}}\bigl(N_{als} - N_{al}\bigr), \qquad
N_{als} = \max\Bigl(0,\ \frac{K_{ECF}/C_{\mathrm{Na}}}{0.00972} - 2\Bigr),$$

where $K_{ECF} = (M_{\mathrm{pl}} + M_{\mathrm{int}})/(V_{\mathrm{pl}} + V_{\mathrm{int}})$ and $C_{\mathrm{Na}} = 144$ mEq/L.
Aldosterone acts through

$$\rho_{al} = \frac{66.4 + 0.273\, C_{al}}{89.6050}, \qquad \gamma_{al} = A_{dt}\, C_{al}^{B_{dt}}, \qquad
\lambda_{al} = A_{cdS}\, C_{al}^{B_{cdS}},$$

where the constants 66.4 and 89.6050 carry units of nmol per mg protein per hour. The gut feedforward signal is
$\gamma_{\mathrm{in}} = \max\bigl(1,\ A_{\mathrm{in}}(M_{\mathrm{gut}} - M_{\mathrm{gut}}^{ss}) + 1\bigr)$, with
$M_{\mathrm{gut}}^{ss} = 0.9\,\Phi_{\mathrm{in}}^{ss}/k_{\mathrm{gut}}$.

**Muscle–kidney cross talk (three variants).** With
$\omega = \max\bigl(0,\ m(K_{\mathrm{IC}} - K_{\mathrm{IC}}^{\mathrm{base}}) + 1\bigr)$, one of the following replaces the
corresponding law above: $\Phi_{dt} = \Phi_{dt}^{eq}\gamma_{al}\gamma_{\mathrm{in}}\,\omega$ with $m = 0.1$;
$\Phi_{cd} = \Phi_{cd}^{eq}\lambda_{al}\,\omega$ with $m = 0.1$; or $\Phi_{cdR} = A_{cd}\Phi_{dtK}\,\omega$ with $m = -0.1$.

## Context

The model is the source's Eqs. (1)–(24) and (27)–(31) with its Materials and methods text and Table 1: the fixed
filtration rate, the 92% proximal reabsorption, the definitions of $K_{ECF}$ and $C_{\mathrm{Na}} = 144$ mEq/L, and the
independent intake. The source's Table 1 gives positive values for the constants listed above as positive, including
$T_{al} = 60$ min, $B_{dt} = 0.238$ and $B_{cdS} = 0.411$, and the source chooses $\Phi_{dt}^{eq}$ so that urinary
excretion is $0.9\,\Phi_{\mathrm{in}}^{ss}$ at steady state.

The insulin factor is an input here. The source's nominal intracellular potassium baseline is
$K_{\mathrm{IC}}^{\mathrm{base}} = 130$ mEq/L (text after its Eq. (28)). The source models the insulin factor with a meal profile of serum insulin (its Eq. (25)) and a
sigmoid in $\log(C_{\mathrm{ins}}/1000)$ (its Eq. (26)), but writes $\log$ without stating a base, so that law is not
stated here. Responses to meals, loading and depletion, and the
roles of the individual controls, are simulation results and are not stated here.

## Sources

- M. M. Stadt, J. Leete, S. Devinyak and A. T. Layton, "A mathematical model of potassium homeostasis: effect of
  feedforward and feedback controls", *PLoS Computational Biology* 18(12), e1010607 (2022),
  <https://doi.org/10.1371/journal.pcbi.1010607>; edition used: the published article as deposited in PubMed Central,
  PMC9812337: Materials and methods, Eqs. (1)–(24) and (27)–(31), and Table 1.
