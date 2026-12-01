# Minimal models of insulin secretion and hepatic insulin extraction

Two minimal models are fitted together to an intravenous glucose tolerance test. A C-peptide model reconstructs pancreatic insulin secretion, and an insulin model of the same structure reconstructs the insulin that reaches the periphery after passing the liver. Their ratio gives a profile of hepatic insulin extraction.

**Definition.** All concentrations are measured above their end-test (basal) values, and $G(t)$ is the measured glucose concentration. The threshold $h$ is a real constant. The definition is restricted to glucose inputs with $G(t)\ge h$ for all $t\ge0$, the case in which the source's provision equation is unambiguous.

*C-peptide model.* Accessible and peripheral C-peptide concentrations $CP_1,CP_2$ obey

$$\dot{CP}_1=-(k_{01}+k_{21})CP_1+k_{12}CP_2+isr(t),\qquad \dot{CP}_2=k_{21}CP_1-k_{12}CP_2,\qquad CP_1(0)=CP_2(0)=0,$$

with transfer rates $k_{01},k_{21},k_{12}>0$ (positivity of these and the other rate constants below is this page's restriction; see Expansion). Secretion is proportional to the releasable insulin $X$ in the $\beta$-cells, which is replenished by a provision $Y$ controlled by glucose above a threshold $h$:

$$isr(t)=mX(t),\qquad \dot X=-mX+Y,\quad X(0)=X_0,\qquad \dot Y=-\alpha\bigl\{Y-\beta[G(t)-h]\bigr\},\quad Y(0)=0,$$

with $m,\alpha,\beta>0$. The insulin secretion rate is $ISR(t)=\bigl[k_{01}C_{1b}+mX(t)\bigr]V_C$, where $C_{1b}$ is the end-test C-peptide concentration and $V_C$ the volume of the accessible compartment.

*Insulin model.* Plasma insulin $I$ obeys

$$\dot I=-nI+idr(t)+U(t)/V_I,\qquad I(0)=0,$$

with disappearance rate $n>0$, distribution volume $V_I$ and exogenous input $U$. The delivery rate $idr=m^{IDR}X^{IDR}$ has the same structure as $isr$, with its own parameters $m^{IDR},\alpha^{IDR},\beta^{IDR},X_0^{IDR}$ and the same threshold $h$. The posthepatic delivery rate is $IDR(t)=\bigl[nI_b+idr(t)\bigr]V_I$.

*Hepatic extraction.* The hepatic extraction profile and its basal value are

$$HE(t)=\frac{ISR(t)-IDR(t)}{ISR(t)}=1-\frac{IDR(t)}{ISR(t)},\qquad HE_b=1-\frac{\Phi_b^{IDR}V_I}{\Phi_bV_C},$$

where $\Phi_b=k_{01}C_{1b}/G_b$ and $\Phi_b^{IDR}=nI_b/G_b$ are the basal responsivities and $G_b$ is the end-test glucose. The quantities $C_{1b},V_C,V_I,I_b,G_b,\Delta G$ are positive and $X_0\ge0$ (restrictions this page makes; see Expansion). The first- and second-phase responsivities are $\Phi_1=X_0/\Delta G$, with $\Delta G$ the maximum glucose increment, and $\Phi_2=\beta$; $\Phi_1^{IDR}$ and $\Phi_2^{IDR}$ are defined in the same way.

## Context

The two models are identified simultaneously, by weighted least squares in each subject, with a common threshold $h$. The source also defines a test-averaged extraction index from the integrals of $ISR$ and $IDR$ over the test. The estimated extraction values are empirical findings for the studied subjects.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. This page covers only part of the source's model. The source calls $k_{01},k_{21},k_{12}$ transfer rate parameters, $n$ the rate constant of insulin disappearance and $m,\alpha,\beta$ (and their delivery-rate counterparts) secretion parameters, without stating their signs; the positivity used here is this page's restriction, consistent with those roles. The source describes $Y$ as tending to a value proportional to glucose above the threshold, but writes the bracket $[G(t)-h]$ without saying whether it is replaced by $0$ when $G<h$. This page therefore excludes glucose inputs that fall below $h$, rather than choosing a convention for them. Eqs. (10)–(15) were read in the page image, because the PDF's text layer scrambles those displays. The positivity of $C_{1b},V_C,V_I,I_b,G_b,\Delta G$ and $X_0\ge0$ are this page's restrictions, so that every denominator is positive. Under $G\ge h$, $Y$ and $X$ stay non-negative, so $ISR\ge k_{01}C_{1b}V_C>0$ and $HE$ is defined. Because concentrations are measured above basal and glucose returns toward its end-test value, a threshold $h>0$ would make the admitted class exclude the source's own test inputs; the page imposes no sign on $h$, and with $h>0$ its coverage is partial.

## Sources

- G. Toffolo, M. Campioni, R. Basu, R. A. Rizza and C. Cobelli, "A minimal model of insulin secretion and kinetics to assess hepatic insulin extraction", *American Journal of Physiology-Endocrinology and Metabolism* 290(1) (2006) E169–E176, <https://doi.org/10.1152/ajpendo.00473.2004>; published article read in its institutional repository copy at <https://www.research.unipd.it/bitstream/11577/2449548/1/E169.pdf>: Methods, "C-peptide model", Eqs. (1)–(8); "Insulin model", Eqs. (9)–(14); "Hepatic insulin extraction", Eqs. (15)–(17); "Model identification".
