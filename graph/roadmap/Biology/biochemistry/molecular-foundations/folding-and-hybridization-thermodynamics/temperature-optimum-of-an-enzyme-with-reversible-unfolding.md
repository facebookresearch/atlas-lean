# Temperature optimum of an enzyme with reversible unfolding

If an enzyme's rate is an Arrhenius rate times the fraction of enzyme that is folded, with a two-state unfolding equilibrium, then the rate has an optimum temperature exactly when the unfolding enthalpy $\Delta H$ exceeds the activation energy $E_a$ (and the optimum falls in the allowed range). At the optimum the folded fraction is exactly $1-E_a/\Delta H$, and the optimum lies below the melting temperature exactly when $\Delta H>2E_a$.

**Setting.** An enzyme exists in a folded, active state N and an unfolded, inactive state U in the [two-state unfolding equilibrium](two-state-unfolding-and-the-van-t-hoff-slope.md), with temperature-independent $\Delta H>0$ and $\Delta S>0$, gas constant $R$, absolute temperature $T>0$, equilibrium constant $K(T)=e^{-(\Delta H-T\Delta S)/(RT)}$ and melting temperature $T_m=\Delta H/\Delta S$. The equilibrium between the two states is reached fast compared with the measurement, and only N is active. The rate is

$$
V(T)=A\,e^{-E_a/(RT)}\cdot\frac{1}{1+K(T)},
$$

with constants $A>0$ and $E_a>0$: an Arrhenius rate times the folded fraction $1/(1+K)$.

**Statement.**

1. $\dfrac{d\ln V}{dT}=\dfrac{E_a\,(1+K)-\Delta H\,K}{RT^2\,(1+K)}$.
2. If $\Delta H\le E_a$, then $V$ is strictly increasing on $(0,\infty)$ and has no optimum.
3. If $\Delta H>E_a$, put $K^*=E_a/(\Delta H-E_a)$. If $K^*<e^{\Delta S/R}$, then $V$ has exactly one maximum, at the unique $T^*$ with $K(T^*)=K^*$, namely $T^*=\Delta H/\big(\Delta S-R\ln K^*\big)$; $V$ is strictly increasing below $T^*$ and strictly decreasing above it. If $K^*\ge e^{\Delta S/R}$, $V$ is strictly increasing on $(0,\infty)$.
4. When $T^*$ exists, the folded fraction there is $1/(1+K^*)=1-E_a/\Delta H$, and $T^*<T_m$, $T^*=T_m$ or $T^*>T_m$ exactly when $\Delta H>2E_a$, $\Delta H=2E_a$ or $\Delta H<2E_a$.

## Context

Enzyme kinetics. The source reviews models of the temperature dependence of enzyme-catalysed rates that all start from an Arrhenius or Eyring rate and lower it by the probability that the enzyme is active, which for some of them is given by a protein stability equilibrium; the Schoolfield model is written with the temperature $T_{1/2}$ at which the enzyme is half active, which here is $T_m$. This page is the simplest member of that family: an Arrhenius rate and high-temperature unfolding only, with no heat-capacity change, no cold inactivation and no irreversible loss of enzyme over time. The source argues that such models have problems as descriptions of real rates; the page states only what follows from the model. Items 1–4 are derived here and are not quoted from the source.

## Depends on

- [Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md)

## Proof depends on

- [Two-state unfolding equilibrium and the van 't Hoff slope at the melting temperature](two-state-unfolding-and-the-van-t-hoff-slope.md)

## Expansion

*Derivation.* Item 1: $\ln V=\ln A-E_a/(RT)-\ln(1+K)$, and by the van 't Hoff relation on the [two-state page](two-state-unfolding-and-the-van-t-hoff-slope.md), $dK/dT=K\,\Delta H/(RT^2)$. So $d\ln V/dT=E_a/(RT^2)-\big(K/(1+K)\big)\Delta H/(RT^2)$, which is item 1. Write $g(K)=E_a-(\Delta H-E_a)K$ for the numerator; $d\ln V/dT$ has the sign of $g(K(T))$. Since $\Delta H>0$, $K(T)$ is strictly increasing in $T$ and maps $(0,\infty)$ onto $(0,e^{\Delta S/R})$. Item 2: if $\Delta H\le E_a$, then $g(K)\ge E_a>0$ for every $K>0$. Item 3: if $\Delta H>E_a$, $g$ is strictly decreasing in $K$ with its only zero at $K^*$, so $g(K(T))$ is positive, zero or negative exactly when $K(T)$ is below, at or above $K^*$. If $K^*<e^{\Delta S/R}$ there is exactly one $T^*$ with $K(T^*)=K^*$, and solving $\Delta S/R-\Delta H/(RT^*)=\ln K^*$ gives $T^*$; otherwise $K(T)<K^*$ for every $T$. Item 4: $1/(1+K^*)=(\Delta H-E_a)/\Delta H$. Since $K$ is strictly increasing and $K(T_m)=1$, $T^*<T_m$ exactly when $K^*<1$, that is when $E_a<\Delta H-E_a$; the other two cases are the same with $=$ and $>$.

## Sources

- J. P. DeLong, J. P. Gibert, T. M. Luhring, G. Bachman, B. Reed, A. Neyer and K. L. Montooth, "The combined effects of reactant kinetics and enzyme stability explain the temperature dependence of metabolic rates", *Ecology and Evolution* 7(11) (2017), 3940–3950, <https://doi.org/10.1002/ece3.2955>; open-access full text read through Europe PMC (PMC5468145), Box 1 (models that begin with an Arrhenius or Eyring rate and reduce it by the probability of the enzyme being active, from a protein stability equilibrium; $T_{1/2}$ as the temperature at which the enzyme is half active).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 5, "Enzymes", Section V.B, "Temperature" (velocity rises with temperature and then falls at higher temperature).
