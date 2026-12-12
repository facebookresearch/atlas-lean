# Warburg Diffusion Impedance and Randles-Circuit Nyquist Characterization

Linearized semi-infinite diffusion gives the Warburg impedance with equal real and negative-imaginary parts, a 45-degree Nyquist line; the Randles circuit without diffusion traces an exact semicircle of diameter equal to the charge-transfer resistance, and with diffusion it approaches a shifted unit-slope line at low frequency.

Use the time convention $e^{i\omega t}$, $\omega>0$. For the couple $\mathrm{O}+ne^-\rightleftharpoons\mathrm{R}$ at equilibrium with bulk concentrations $c_O^*,c_R^*>0$, diffusion coefficients $D_O,D_R>0$, electrode area $A>0$ and temperature $T$, define

$$
\sigma_W=\frac{RT}{n^2F^2A\sqrt2}\left(\frac{1}{c_O^*\sqrt{D_O}}+\frac{1}{c_R^*\sqrt{D_R}}\right).
$$

1. (Warburg.) For small-amplitude sinusoidal perturbations, linearizing Fick's law on $x>0$ with bounded solutions and the surface flux condition, the mass-transfer impedance is $Z_W(\omega)=\sigma_W(1-i)\omega^{-1/2}$, so $\operatorname{Re}Z_W=-\operatorname{Im}Z_W=\sigma_W\omega^{-1/2}$.

2. (Randles circuit.) Let $R_s,R_{ct},C_{dl}>0$ and

    $$
    Z(\omega)=R_s+\left(i\omega C_{dl}+\frac{1}{R_{ct}+Z_W(\omega)}\right)^{-1}.
    $$

    If $\sigma_W=0$, then for all $\omega>0$

    $$
    \left(\operatorname{Re}Z-R_s-\frac{R_{ct}}{2}\right)^2+(\operatorname{Im}Z)^2=\frac{R_{ct}^2}{4},\qquad \operatorname{Im}Z<0,
    $$

    so $\omega\mapsto Z(\omega)$ is a bijection of $(0,\infty)$ onto the open lower semicircle with endpoints $R_s$ and $R_s+R_{ct}$, and $-\operatorname{Im}Z$ attains its maximum $R_{ct}/2$ exactly at $\omega=1/(R_{ct}C_{dl})$.

3. If $\sigma_W>0$, then as $\omega\to0$,

$$
-\operatorname{Im}Z(\omega)-\big(\operatorname{Re}Z(\omega)-R_s-R_{ct}+2\sigma_W^2C_{dl}\big)\to0,
$$

while $\operatorname{Re}Z\to\infty$: the locus approaches a line of unit slope through $R_s+R_{ct}-2\sigma_W^2C_{dl}$.

## Context

These formulas are the basis of electrochemical impedance spectroscopy: the semicircle gives the charge-transfer resistance and double-layer capacitance, and the 45-degree tail measures diffusion.

## Depends on

None.

## Proof depends on

None.

## Expansion

For item 1, perturbations $\delta c_j(x)e^{i\omega t}$ solve $i\omega\,\delta c_j=D_j\delta c_j''$, so the bounded solution is $\delta c_j(0)e^{-x\sqrt{i\omega/D_j}}$; the flux condition relates $\delta c_j(0)$ to the current, the linearized Nernst-type relation converts surface concentrations into potential, and $1/\sqrt{i}=(1-i)/\sqrt2$ gives $Z_W$. For item 2, $Z-R_s=R_{ct}/(1+iu)$ with $u=\omega R_{ct}C_{dl}$, so $\operatorname{Re}=R_{ct}/(1+u^2)$ and $\operatorname{Im}=-R_{ct}u/(1+u^2)$, which satisfy the circle identity; $u/(1+u^2)$ is maximal exactly at $u=1$. For item 3, write $W=s(1-i)$ with $s=\sigma_W\omega^{-1/2}$; then $(R_{ct}+W)/(1+i\omega C_{dl}(R_{ct}+W))=R_{ct}+W-i\omega C_{dl}(R_{ct}+W)^2+o(1)$, and $-i\omega C_{dl}W^2=-2\sigma_W^2C_{dl}$ while the other correction terms vanish, giving $Z=R_s+R_{ct}-2\sigma_W^2C_{dl}+s-is+o(1)$. Prerequisites: the linearized interfacial boundary condition for a reversible couple and complex-variable asymptotics of the rational expression.

## Sources

- [E. Warburg, Ueber das Verhalten sogenannter unpolarisirbarer Elektroden gegen Wechselstrom, Ann. Phys. 303 (1899) 493–499](https://doi.org/10.1002/andp.18993030302)
- [J. E. B. Randles, Kinetics of rapid electrode reactions, Discuss. Faraday Soc. 1 (1947) 11–19](https://doi.org/10.1039/DF9470100011)
