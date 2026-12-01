# Settling-point model of leptin-regulated energy balance

This model of murine energy balance lets fat tissue secrete leptin, lets brain leptin suppress food intake and raise energy expenditure through saturating functions, and closes the loop through the energy stored as fat. A steady state balances intake and expenditure without an explicit set point; neither its existence nor convergence to it is asserted for all parameters admitted below.

**Definition.** Let $E(t)$ be the energy stored as fat, $FM=E/\rho_{\mathrm{fat}}$ the fat mass, $FFM$ the fat-free mass, a constant (the source's assumption that "FFM is relatively constant"), and $BM=FM+FFM$ the body mass. Let $L_p(t)$ be the plasma leptin concentration, with constants: blood volume $V_b$, synthesis rate per unit fat mass $R_{\mathrm{syn}}$, glomerular filtration rate $\mathrm{GFR}$ and renal clearance $\mathrm{RC}$. Plasma leptin obeys

$$\frac{d(V_bL_p)}{dt}=FM\cdot R_{\mathrm{syn}}-\mathrm{GFR}\cdot\mathrm{RC}\cdot L_p,$$

brain leptin is

$$L_b=k_1\frac{L_p}{k_2+L_p}+k_3L_p,$$

and with the metabolizable energy density $\rho_{\mathrm{food}}$ of food and constants $k_1,\dots,k_8$,

$$\frac{dE}{dt}=\rho_{\mathrm{food}}\,k_4\Bigl(1-\frac{L_b}{k_5+L_b}\Bigr)-k_6\,BM\Bigl(1+k_7\frac{L_b}{k_8+L_b}\Bigr),$$

where the first term is energy intake (food intake $k_4(1-L_b/(k_5+L_b))$, equal to $k_4$ without leptin) and the second is energy expenditure ($k_6BM$ without leptin). This page restricts the parameters and solutions as follows (see Expansion): $V_b>0$ is a constant, and $k_1,\dots,k_8$, $R_{\mathrm{syn}}$, $\mathrm{GFR}$, $\mathrm{RC}$, $\rho_{\mathrm{food}}$, $\rho_{\mathrm{fat}}$ and $FFM$ are positive; solutions start with $E(0)>0$ and $L_p(0)\ge0$ and are considered only on the maximal time interval on which $E>0$.

## Context

The source contrasts this "settling point" model with a "set-point" model in which intake and expenditure follow proportional–integral feedback on the deviation of brain leptin from a set point; it argues from simulations of leptin deficiency, leptin resistance and dietary changes that the settling-point model, or a combination with a set point acting only at low leptin, fits the data better. Those comparisons are numerical findings for the fitted parameter values.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The positivity of the parameters is this page's restriction: the source states no domains, and its main-text Table 1 values are all positive. The blood volume is not in Table 1, and the supplement that may give it was not read, so $V_b>0$ constant is also this page's restriction. The restriction on solutions is needed because $E>0$ is not forward invariant: at $E=0$ the right-hand side of $dE/dt$ can be negative (intake below $k_6\,FFM$ times the expenditure factor), after which a negative fat mass could drive $L_p$ negative. While $E>0$ and $L_p(0)\ge0$, $L_p$ stays non-negative, so $L_b\ge0$ and every denominator $k_2+L_p$, $k_5+L_b$, $k_8+L_b$ stays positive. The saturating terms are Michaelis–Menten functions of $L_p$ and $L_b$; the source's symbols $\mathrm{BloodVolume}$, $\mathrm{RenClearance}$, $\mathrm{Lep}_{\mathrm{plasma}}$ and $\mathrm{Lep}_{\mathrm{Brain}}$ are written $V_b$, $\mathrm{RC}$, $L_p$ and $L_b$.

## Sources

- J. Tam, D. Fukumura and R. K. Jain, "A Mathematical Model of Murine Metabolic Regulation by Leptin: Energy Balance and Defense of a Stable Body Weight", *Cell Metabolism* 9(1) (2009) 52–63, <https://doi.org/10.1016/j.cmet.2008.11.005>; author manuscript of the published article read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2643084/> (MathML displays; numbering is the manuscript's): Methods, "Leptin production and transport", Equations 1–2; "Settling point model", Equations 3–7 and the constancy of fat-free mass; "Set-point model" (the comparison model).
