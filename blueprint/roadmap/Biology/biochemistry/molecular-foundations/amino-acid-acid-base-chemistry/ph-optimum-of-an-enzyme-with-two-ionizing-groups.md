# pH optimum of an enzyme with two ionizing groups

If an enzyme is active only in the form that has lost one of two dissociable protons, its rate at a given pH is $v=V/(1+10^{\,pK_1-\mathrm{pH}}+10^{\,\mathrm{pH}-pK_2})$. The rate traces a bell-shaped curve, symmetric about the optimum $\mathrm{pH}=(pK_1+pK_2)/2$, where it reaches $V/(1+2\cdot10^{-(pK_2-pK_1)/2})$; on a log scale its slopes tend to $+1$ at low pH and $-1$ at high pH.

**Setting.** An enzyme has two dissociable protons and exists in three forms, $\mathrm{EH_2}$, $\mathrm{EH^-}$ and $\mathrm E^{2-}$ (charges may be shifted by a constant), with macroscopic stepwise acid dissociation constants $K_1,K_2>0$ as in the [proton binding polynomial](proton-binding-polynomial-and-mean-charge.md) with $N=2$: at equilibrium, with ideal activities and hydrogen-ion concentration $h>0$,

$$
h\,[\mathrm{EH^-}]=K_1\,[\mathrm{EH_2}],\qquad h\,[\mathrm E^{2-}]=K_2\,[\mathrm{EH^-}].
$$

Write $pK_j=-\log_{10}K_j$, $\mathrm{pH}=-\log_{10}h$, $E_{\mathrm T}=[\mathrm{EH_2}]+[\mathrm{EH^-}]+[\mathrm E^{2-}]>0$ and $\Delta=pK_2-pK_1$, a real number of either sign. The protonation step is fast compared with catalysis, and only the singly deprotonated form $\mathrm{EH^-}$ is active, so that the rate is $v=V\,[\mathrm{EH^-}]/E_{\mathrm T}$ for a constant $V>0$, the rate if all the enzyme were in the active form.

**Statement.**

1. $v(\mathrm{pH})=\dfrac{V}{1+10^{\,pK_1-\mathrm{pH}}+10^{\,\mathrm{pH}-pK_2}}$, equivalently $\log_{10}v=\log_{10}V-\log_{10}\big(1+10^{\,pK_1-\mathrm{pH}}+10^{\,\mathrm{pH}-pK_2}\big)$. In particular $0<v<V$.
2. With $\mathrm{pH}^*=(pK_1+pK_2)/2$, $v(\mathrm{pH}^*+t)=v(\mathrm{pH}^*-t)$ for every real $t$; $v$ is strictly increasing for $\mathrm{pH}<\mathrm{pH}^*$ and strictly decreasing for $\mathrm{pH}>\mathrm{pH}^*$; and its maximum is $v(\mathrm{pH}^*)=V/(1+2\cdot10^{-\Delta/2})$.
3. $\dfrac{d\log_{10}v}{d\,\mathrm{pH}}\to+1$ as $\mathrm{pH}\to-\infty$ and $\to-1$ as $\mathrm{pH}\to+\infty$.
4. At $\mathrm{pH}=pK_1$ and at $\mathrm{pH}=pK_2$ the rate is $V/(2+10^{-\Delta})$. So when $\Delta\ge2$, the maximum is at least $V/1.2$ and the rate at each $pK$ is between $V/2.01$ and $V/2$.

## Context

Enzyme kinetics. Item 1 is the double-ionization model to which the first source fits its measured rates to read off $pK_{a1}$ and $pK_{a2}$; the page derives it from the active-form assumption. The model explains why so many enzymes have a bell-shaped pH–activity curve with an optimum between two group $pK$ values. It is an idealization: the constants are apparent ones, the same form can arise from other mechanisms, and it says nothing about loss of activity by unfolding at extreme pH.

## Depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)

## Proof depends on

- [Proton binding polynomial and mean charge](proton-binding-polynomial-and-mean-charge.md)

## Expansion

*Derivation.* Item 1: from the equilibrium relations, $[\mathrm{EH_2}]=(h/K_1)[\mathrm{EH^-}]$ and $[\mathrm E^{2-}]=(K_2/h)[\mathrm{EH^-}]$, so $[\mathrm{EH^-}]/E_{\mathrm T}=1/(1+h/K_1+K_2/h)$; this is the fraction $p_1$ of the [proton binding polynomial](proton-binding-polynomial-and-mean-charge.md) with $N=2$. Also $h/K_1=10^{\,pK_1-\mathrm{pH}}$ and $K_2/h=10^{\,\mathrm{pH}-pK_2}$. The denominator exceeds $1$, so $0<v<V$. Item 2: put $D(\mathrm{pH})=10^{\,pK_1-\mathrm{pH}}+10^{\,\mathrm{pH}-pK_2}$. At $\mathrm{pH}=\mathrm{pH}^*+t$, $pK_1-\mathrm{pH}=-\Delta/2-t$ and $\mathrm{pH}-pK_2=-\Delta/2+t$, so $D=10^{-\Delta/2}(10^{-t}+10^{t})$. This is even in $t$, and $10^{t}+10^{-t}$ is strictly increasing for $t>0$ with minimum $2$ at $t=0$; since $v=V/(1+D)$, the claims follow. Item 3: $d\log_{10}v/d\,\mathrm{pH}=(10^{\,pK_1-\mathrm{pH}}-10^{\,\mathrm{pH}-pK_2})/(1+D)$, and the first term dominates as $\mathrm{pH}\to-\infty$ and the second as $\mathrm{pH}\to+\infty$. Item 4: at $\mathrm{pH}=pK_1$, $D=1+10^{-\Delta}$, and at $\mathrm{pH}=pK_2$, $D=10^{-\Delta}+1$. For $\Delta\ge2$, $2\cdot10^{-\Delta/2}\le0.2$ and $10^{-\Delta}\le0.01$.

## Sources

- M. Kryl, V. Sedláček and I. Kučera, "Structural Insight into Catalysis by the Flavin-Dependent NADH Oxidase (Pden_5119) of *Paracoccus denitrificans*", *International Journal of Molecular Sciences* 24(4) (2023), 3732, <https://doi.org/10.3390/ijms24043732>; open-access full text read through Europe PMC (PMC9963409), Section 4.3, "Enzyme Activity Assay" (the single- and double-ionization models $\log v=(\log v)_{\max}-\log(1+10^{\,pK_{a1}-\mathrm{pH}}+10^{\,\mathrm{pH}-pK_{a2}})$ used to fit the pH–rate data).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 5, "Enzymes", Section V.C, "pH" (subsections on the effect of pH on the ionization of the active site and on the variable pH optimum).
