# Ocean acidification: monotonic H+ increase and carbonate-ion depletion under rising pCO2

In the reduced carbonate-alkalinity model, with carbonate alkalinity $A=[\mathrm{HCO_3^-}]+2[\mathrm{CO_3^{2-}}]>0$ held fixed, raising the $\mathrm{CO_2}$ partial pressure $p$ strictly raises $[\mathrm{H^+}]$, so pH falls, and strictly lowers $[\mathrm{CO_3^{2-}}]$, which behaves like $K_2A^2/(K_1K_0p)$ when bicarbonate dominates $A$.

Fix temperature, salinity and pressure, so that the solubility $K_0>0$ and the stoichiometric dissociation constants $K_1,K_2>0$ are fixed. The reduced model drops borate, water and all other noncarbonate alkalinity terms and imposes, as an explicit hypothesis, that the carbonate alkalinity $A$ stays fixed. Only after those terms are dropped does fixed $A$ stand for fixed total alkalinity, which [gas exchange leaves unchanged](total-alkalinity-invariance-under-co2-gas-exchange.md); in real seawater the carbonate part of alkalinity can change at fixed total alkalinity. For $p>0$ the equilibrium state satisfies, with $h=[\mathrm{H^+}]>0$,

$$
[\mathrm{CO_2^{\ast}}]=K_0p,\qquad [\mathrm{HCO_3^-}]=\frac{K_0K_1p}{h},\qquad [\mathrm{CO_3^{2-}}]=\frac{K_0K_1K_2p}{h^2},\qquad A=\frac{K_0K_1p\,(h+2K_2)}{h^2}.
$$

Write $q=(K_1/K_2)K_0p>0$ and $s=4A+q$.

**Theorem.** For each $p>0$ the alkalinity equation has exactly one solution $h=h(p)>0$, and $x(p)=[\mathrm{CO_3^{2-}}]$ is the unique root in $(0,A/2)$ of $(A-2x)^2=qx$; explicitly

$$
h(p)=\frac{K_0K_1p+\sqrt{(K_0K_1p)^2+8AK_0K_1K_2p}}{2A},\qquad x(p)=\frac{4A+q-\sqrt{q^2+8Aq}}{8}.
$$

Both are differentiable on $(0,\infty)$ with

$$
\frac{dh}{dp}=\frac{K_0K_1\,(h+2K_2)}{\sqrt{(K_0K_1p)^2+8AK_0K_1K_2p}}>0,\qquad \frac{dx}{dp}=-\frac{x\,q/p}{4(A-2x)+q}<0,
$$

so $\mathrm{pH}=-\log_{10}h$ and $[\mathrm{CO_3^{2-}}]$ are strictly decreasing in $p$. Moreover $A^2/s<x(p)\le A^2/(s-8A^2/s)$, so $x(p)\,q/A^2\to1$ as $q/A\to\infty$: then $[\mathrm{HCO_3^-}]=A-2x\to A$, bicarbonate carries almost all of the carbonate alkalinity, and $[\mathrm{CO_3^{2-}}]\sim K_2A^2/(K_1K_0p)$. This limit is a statement about the reduced model, not about real seawater at extreme $p\mathrm{CO_2}$.

## Depends on

- [Bjerrum carbonate speciation fractions and bicarbonate maximum](bjerrum-carbonate-speciation-fractions.md)
- [Revelle buffer factor at fixed alkalinity](../../carbon-cycle-feedbacks-and-impulse-response/revelle-buffer-factor-from-alkalinity.md)

## Proof depends on

- [Bjerrum carbonate speciation fractions and bicarbonate maximum](bjerrum-carbonate-speciation-fractions.md)

## Expansion

For fixed $p$, $h\mapsto K_0K_1p(h+2K_2)/h^2$ is strictly decreasing from $+\infty$ to $0$ on $(0,\infty)$, so the alkalinity equation $Ah^2-K_0K_1p\,h-2K_0K_1K_2p=0$ has one positive root, the formula above. Implicit differentiation gives $dh/dp=K_0K_1(h+2K_2)/(2Ah-K_0K_1p)$, and $2Ah-K_0K_1p$ is the square root of the discriminant. The mass-action laws give $[\mathrm{HCO_3^-}]^2/[\mathrm{CO_3^{2-}}]=q$, and $[\mathrm{HCO_3^-}]=A-2x$, so $\varphi(x)=(A-2x)^2-qx=0$, where $\varphi$ is strictly decreasing on $[0,A/2]$ from $A^2$ to $-qA/2$. Differentiating $\varphi(x,q)=0$ gives $dx/dq=-x/(4(A-2x)+q)$, and $dq/dp=q/p$. Rationalizing, $x=2A^2/(s+\sqrt{s^2-16A^2})$; the bounds follow from $s-16A^2/s\le\sqrt{s^2-16A^2}<s$, valid because $s>4A$.

## Sources

- K. Caldeira and M. E. Wickett, Anthropogenic carbon and ocean pH, Nature 425 (2003), 365, [DOI:10.1038/425365a](https://doi.org/10.1038/425365a)
- R. E. Zeebe and D. Wolf-Gladrow, CO2 in Seawater: Equilibrium, Kinetics, Isotopes, Elsevier (2001), Sections 1.2.2 and 1.6.5, [DOI:10.1016/S0422-9894(01)80002-7](https://doi.org/10.1016/S0422-9894%2801%2980002-7)
