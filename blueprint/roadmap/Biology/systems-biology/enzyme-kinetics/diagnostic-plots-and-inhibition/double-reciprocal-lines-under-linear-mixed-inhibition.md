# Double-reciprocal lines under linear mixed inhibition

Under the linear mixed-inhibition law, each inhibitor level gives a straight double-reciprocal line whose slope and intercept are affine in the inhibitor concentration. Competitive lines share their $1/v$ intercept and uncompetitive lines are parallel. For two finite constants all lines pass through one point, which lies on the $1/s$ axis exactly for pure noncompetitive inhibition.

**Setting.** Let $v(s,i)$ be the [linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md) with $V,K_m>0$ and $K_{ic},K_{iu}\in(0,\infty]$, at free inhibitor $i\ge0$. For each $i$ let $L_i$ be the line

$$L_i:\quad y=A(i)+B(i)\,x,\qquad A(i)=\frac{1}{V}\Bigl(1+\frac{i}{K_{iu}}\Bigr),\qquad B(i)=\frac{K_m}{V}\Bigl(1+\frac{i}{K_{ic}}\Bigr),$$

in the plane with $x=1/s$ and $y=1/v$, taken on all of $\mathbb R$; only its part with $x>0$ corresponds to substrate concentrations.

**Statement.**

1. For all $s>0$ and $i\ge0$, $v(s,i)>0$ and the point $(1/s,\,1/v(s,i))$ lies on $L_i$.
2. *Replots.* $i\mapsto B(i)$ and $i\mapsto A(i)$ are affine. If $K_{ic}<\infty$, the slope replot $B$ vanishes only at $i=-K_{ic}$; if $K_{iu}<\infty$, the intercept replot $A$ vanishes only at $i=-K_{iu}$; an infinite constant makes the corresponding replot constant.
3. *Patterns.* Let $i_1\ne i_2$.
   - Competitive ($K_{ic}<\infty=K_{iu}$): $L_{i_1}$ and $L_{i_2}$ meet exactly at $(0,1/V)$, on the $1/v$ axis.
   - Uncompetitive ($K_{ic}=\infty>K_{iu}$): $L_{i_1}$ and $L_{i_2}$ are distinct and parallel, with slope $K_m/V$.
   - Both finite: $L_{i_1}$ and $L_{i_2}$ meet exactly at the point $(x^*,y^*)$ below, which does not depend on $i_1,i_2$, so all lines of the family pass through it.

$$x^*=-\frac{K_{ic}}{K_m\,K_{iu}},\qquad y^*=\frac{1}{V}\Bigl(1-\frac{K_{ic}}{K_{iu}}\Bigr)$$

The common point has $x^*<0$, and $y^*=0$, $y^*>0$ or $y^*<0$ according as $K_{ic}=K_{iu}$ (pure noncompetitive, then $x^*=-1/K_m$), $K_{ic}<K_{iu}$ (predominantly competitive) or $K_{ic}>K_{iu}$ (predominantly uncompetitive).

The pattern is a property of the rate law in free concentrations, not of a mechanism. Any mechanism with the same steady-state law gives the same lines, and a law in total inhibitor can mimic another pattern: a competitive inhibitor that binds tightly enough to deplete its free concentration gives an apparent mixed pattern with $K_{iu}\ge K_{ic}$.

## Context

Undergraduate to graduate enzymology. Items 2 and 3 are why $K_{ic}$ and $K_{iu}$ were once called slope and intercept inhibition constants. Read the other way, the common point locates the ratio $K_{ic}/K_{iu}$. The common point and the replot intercepts lie at negative $x$ or negative $i$, outside every measurement, so they are extrapolations of fitted lines, with the error behaviour noted on the [double-reciprocal page](lineweaver-burk-double-reciprocal-form.md). The case-specific consequences are on [uncompetitive inhibition](uncompetitive-inhibition-apparent-constants.md) and [pure noncompetitive inhibition](pure-noncompetitive-inhibition-apparent-constants.md).

## Depends on

- [Linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md)
- [Lineweaver–Burk double-reciprocal form](lineweaver-burk-double-reciprocal-form.md)

## Proof depends on

- [Linear mixed-inhibition rate law](linear-mixed-inhibition-rate-law.md)
- [Lineweaver–Burk double-reciprocal form](lineweaver-burk-double-reciprocal-form.md)

## Expansion

Item 1 is the double-reciprocal form applied to $V^{\mathrm{app}}(i)$ and $K_m^{\mathrm{app}}(i)$: $1/V^{\mathrm{app}}=A(i)$ and $K_m^{\mathrm{app}}/V^{\mathrm{app}}=B(i)$. Item 2 is immediate. For item 3, $L_{i_1}$ and $L_{i_2}$ meet where $(A(i_1)-A(i_2))+(B(i_1)-B(i_2))x=0$, that is $(i_1-i_2)\bigl(1/(VK_{iu})+(K_m/(VK_{ic}))\,x\bigr)=0$ with $1/\infty=0$. In the competitive case this forces $x=0$; in the uncompetitive case the slopes agree and the intercepts differ, so there is no solution; with both finite it forces $x=x^*$, and substituting into $L_i$ gives $y^*$ for every $i$.

## Sources

- NC-IUB Panel on Enzyme Kinetics (A. Cornish-Bowden, H. B. F. Dixon, K. J. Laidler, I. H. Segel, J. Ricard, S. F. Velick and E. C. Webb), "Symbolism and terminology in enzyme kinetics, Recommendations 1981", *European Journal of Biochemistry* 128 (1982) 281–291; web version Section 6.4 (Eqs. (21)–(22); $K_{ic}$ and $K_{iu}$ can in principle be determined from the effects of inhibitor on the slopes and ordinate intercepts of plots of $1/v$ against $1/[\mathrm A]$; the constants are operational and need not be dissociation constants), <https://iubmb.qmul.ac.uk/kinetics/ek4t6.html>.
- A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms and mechanistic irrelevance of the formal two-site model", *Journal of Enzyme Inhibition and Medicinal Chemistry* 38(1) (2023) 2245168, Figure 1B legend (in a $1/V$ against $1/[\mathrm S]$ plot competitive lines meet on the $1/V$ axis; mixed-type lines meet left of the $1/V$ axis, on the $1/[\mathrm S]$ axis for pure non-competitive inhibition, above it when $K_{ic}<K_{iu}$ and below it when $K_{ic}>K_{iu}$; the legend prints the common abscissa as $-K_{ic}/K_{iu}$, which is $x^*$ in units with $K_m=1$), Results, "Case I – tight-binding inhibitors" (simulated competitive inhibitors at $[\mathrm I]/[\mathrm E]$ below about 10 show slope and intercept effects in the double-reciprocal plot, mimicking mixed inhibition with apparent $K_{iu}\ge K_{ic}$), and Introduction (no bijective relation between inhibition type and mechanism), <https://doi.org/10.1080/14756366.2023.2245168>.
