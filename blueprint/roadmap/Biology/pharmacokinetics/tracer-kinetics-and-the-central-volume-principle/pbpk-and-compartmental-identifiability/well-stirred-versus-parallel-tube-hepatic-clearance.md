# Well-stirred versus parallel-tube hepatic clearance ordering

For identical positive hepatic blood flow, unbound drug fraction, and intrinsic metabolic clearance, the parallel-tube sinusoidal model always predicts strictly greater hepatic extraction and clearance than the well-stirred venous-equilibrium model, while both agree in the low- and high-extraction limits.

**Theorem (Pang–Rowland hepatic clearance ordering).** Fix hepatic blood flow $Q_H > 0$, unbound blood fraction $f_u \in (0, 1]$, and intrinsic hepatic metabolic clearance $CL_{\mathrm{int}} > 0$, and put $x = f_u CL_{\mathrm{int}} / Q_H > 0$. Define the **well-stirred** and **parallel-tube** hepatic extraction ratios $E^{\mathrm{WS}} = x / (1 + x)$ and $E^{\mathrm{PT}} = 1 - e^{-x}$ and corresponding hepatic clearances

$$CL_H^{\mathrm{WS}} = Q_H\,E^{\mathrm{WS}} = \frac{Q_H\,f_u\,CL_{\mathrm{int}}}{Q_H + f_u\,CL_{\mathrm{int}}}, \qquad CL_H^{\mathrm{PT}} = Q_H\,E^{\mathrm{PT}} = Q_H\Bigl(1 - e^{-f_u CL_{\mathrm{int}} / Q_H}\Bigr).$$

**1. (Strict clearance ordering.)** For every $x > 0$,

$$0 < CL_H^{\mathrm{WS}} < CL_H^{\mathrm{PT}} < Q_H.$$

**2. (Low-extraction capacity-limited limit.)** As $x \to 0^+$, both $CL_H^{\mathrm{WS}} / (f_u CL_{\mathrm{int}}) \to 1$ and $CL_H^{\mathrm{PT}} / (f_u CL_{\mathrm{int}}) \to 1$.

**3. (High-extraction perfusion-limited limit.)** As $x \to \infty$, both $CL_H^{\mathrm{WS}} \to Q_H$ and $CL_H^{\mathrm{PT}} \to Q_H$, while the ratio of surviving fractions $(1 - E^{\mathrm{PT}})/(1 - E^{\mathrm{WS}}) = (1 + x) e^{-x} \to 0$.

**Proof sketch.** Because $e^x > 1 + x$ for every $x > 0$, multiplying by $e^{-x} / (1 + x) > 0$ gives $1/(1 + x) > e^{-x}$, hence $x / (1 + x) = 1 - 1/(1 + x) < 1 - e^{-x} < 1$. Multiplying by $Q_H > 0$ proves (1). Dividing by $x$ yields $1/(1 + x) \to 1$ and $(1 - e^{-x})/x \to 1$ as $x \to 0^+$ (2), while $x/(1 + x) \to 1$ and $1 - e^{-x} \to 1$ as $x \to \infty$, and the surviving-fraction ratio equals $(1 + x) e^{-x} \to 0$ (3).

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Rowland, L. Z. Benet, and G. G. Graham, "Clearance concepts in pharmacokinetics", *Journal of Pharmacokinetics and Biopharmaceutics* 1(2) (1973), 123–136, <https://doi.org/10.1007/BF01059626>.
- K. S. Pang and M. Rowland, "Hepatic clearance of drugs. I. Theoretical considerations of a 'well-stirred' model and a 'parallel tube' model", *Journal of Pharmacokinetics and Biopharmaceutics* 5(6) (1977), 625–653 (comparison of well-stirred and parallel-tube hepatic clearance), <https://doi.org/10.1007/BF01059688>.
