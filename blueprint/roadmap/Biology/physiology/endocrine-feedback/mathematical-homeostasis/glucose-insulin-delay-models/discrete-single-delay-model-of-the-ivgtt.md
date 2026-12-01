# Discrete single-delay model of the intravenous glucose tolerance test

The discrete single-delay model describes plasma glucose and insulin after an intravenous glucose bolus by two delay differential equations: insulin removes glucose by a bilinear term, and second-phase insulin secretion is a saturating Hill function of the glucose concentration a fixed time earlier.

**Definition.** Let $G(t)$ (mM) and $I(t)$ (pM) be the plasma glucose and insulin concentrations at time $t$ (min) after the bolus. The parameters are the basal concentrations $G_b,I_b>0$; the glucose distribution volume $V_g>0$ and the dose $D_g>0$, with $G_\Delta=D_g/V_g$; the net insulin-dependent glucose uptake rate per unit insulin $K_{xgI}>0$; the net insulin-independent balance $T_{gh}$; the insulin disappearance rate $K_{xi}>0$; the insulin distribution volume $V_i>0$; the maximal second-phase release rate $T_{igmax}>0$; the half-maximal glycemia $G^*>0$; the pancreatic delay $\tau_g>0$; the exponent $\gamma\ge0$; and the first-phase insulin increment per unit glucose increment $I_{\Delta G}$. The model is stated for positive glucose concentrations, $G_b>0$ and $G(t)>0$, where the powers $(G/G^*)^{\gamma}$ are the ordinary ones; the source gives the secretion term no value at $G=0$ and cites other work for the positivity of solutions, so the state $G=0$ is outside this definition. The equations are

$$\frac{dG(t)}{dt}=-K_{xgI}\,I(t)\,G(t)+\frac{T_{gh}}{V_g},$$

$$\frac{dI(t)}{dt}=-K_{xi}\,I(t)+\frac{T_{igmax}}{V_i}\,\frac{\bigl(G(t-\tau_g)/G^*\bigr)^{\gamma}}{1+\bigl(G(t-\tau_g)/G^*\bigr)^{\gamma}},$$

for $t>0$, with the history and initial data

$$G(t)=G_b\ \ (t<0),\qquad G(0)=G_b+G_\Delta,\qquad I(0)=I_b+I_{\Delta G}\,G_\Delta .$$

For $\gamma>0$ the secretion term is $T_{igmax}/V_i$ times the [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md) with half-saturation constant $G^*$ and coefficient $\gamma$, evaluated at $G(t-\tau_g)>0$; for $\gamma=0$ the secretion fraction is the constant $1/2$, so second-phase secretion does not respond to glucose. The bolus enters only through the jump of $G$ at $t=0$ and the first-phase insulin increment $I_{\Delta G}G_\Delta$. Requiring $(G_b,I_b)$ to be a steady state of both equations fixes two parameters (for every $\gamma\ge0$, since $G_b>0$):

$$T_{gh}=K_{xgI}\,I_b\,G_b\,V_g,\qquad T_{igmax}=K_{xi}\,I_b\,V_i\,\frac{1+(G_b/G^*)^{\gamma}}{(G_b/G^*)^{\gamma}} .$$

The exponent $\gamma$ sets the shape of the secretion response: $\gamma=1$ gives a Michaelis–Menten response with half-maximal glycemia $G^*$, $\gamma>1$ a sigmoidal one, and $0<\gamma<1$ a Michaelis–Menten-like one with sharper curvature towards the asymptote. Applying the minimal-model definition of insulin sensitivity, $-\partial^2\dot G/\partial I\,\partial G$, to this model gives $K_{xgI}$.

## Context

The model's glucose equation lumps insulin-dependent uptake and insulin-dependent hepatic output into one bilinear term, and its zero-order term $T_{gh}/V_g$ is the net of constant hepatic output and insulin-independent (mainly brain) uptake. Its source compares four variants, with or without a first-order glucose elimination term $-K_{xg}G$ and with or without a delay in insulin action, and selects this one, without either, by the Akaike criterion on its data set; that model selection is an empirical finding about the fitted data, not part of the definition.

## Depends on

- [Hill response function](../../../../systems-biology/enzyme-kinetics/goldbeter-koshland-ultrasensitivity/hill.md)

## Proof depends on

None.

## Expansion

This page is a definition. For $G>0$, dividing numerator and denominator by $(G^*)^\gamma$ writes the secretion fraction as $G^\gamma/((G^*)^\gamma+G^\gamma)$, the Hill response; at $\gamma=0$ both powers equal $1$. The two steady-state identities follow by setting both right-hand sides to zero at $G=G_b$, $I=I_b$ (with $G(t-\tau_g)=G_b$), and the insulin-sensitivity identity by differentiating the glucose right-hand side once in $G$ and once in $I$. Positivity is automatic for positive data: at $G=0$, $G'=T_{gh}/V_g=K_{xgI}I_bG_b>0$ by the steady-state identity, and at $I=0$, $I'\ge0$.

## Sources

- S. Panunzi, P. Palumbo and A. De Gaetano, "A discrete Single Delay Model for the Intra-Venous Glucose Tolerance Test", *Theoretical Biology and Medical Modelling* 4(1) (2007) 35, <https://doi.org/10.1186/1742-4682-4-35>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC2072949/>, Methods, "The discrete Single Delay Model": Equations (1) and (2) with their history and initial conditions, Table 2 (the four tested variants), Table 3 (symbols, units and the meaning of $\gamma$, $G^*$, $T_{igmax}$ and $I_{\Delta G}$), the steady-state relations for $T_{gh}$ and $T_{igmax}$, and the insulin-sensitivity derivation; displays read in the article's MathML.
