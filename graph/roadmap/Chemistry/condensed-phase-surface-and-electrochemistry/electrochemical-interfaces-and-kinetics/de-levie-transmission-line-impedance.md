# De Levie Transmission-Line Impedance of Porous Electrodes

A single electrolyte-filled pore behaves as a distributed transmission line, whose input impedance is an explicit hyperbolic cotangent; for capacitive walls it shows a constant 45-degree phase at high frequency and a capacitor in series with one third of the pore resistance at low frequency.

Let a cylindrical pore occupy $0\le x\le l$ ($l>0$) in a perfectly conducting solid, with electrolyte resistance $R>0$ per unit length and interfacial impedance $Z\in\mathbb{C}\setminus\{0\}$ per unit length (with $\operatorname{Re}Z\ge0$), at angular frequency $\omega>0$ in the convention $e^{i\omega t}$. Let $V(x)$ be the complex interfacial potential difference and $I(x)$ the axial electrolyte current, satisfying

$$
\frac{dV}{dx}=-R\,I,\qquad \frac{dI}{dx}=-\frac{V}{Z}\quad(0<x<l),\qquad V(0)=V_0,\qquad I(l)=0.
$$

Let $\sqrt{\cdot}$ denote the principal square root and $k=\sqrt{R/Z}$, so $\operatorname{Re}k>0$. If $\cosh(kl)\ne0$ and $\sinh(kl)\ne0$, the pore impedance $Z_{pore}=V_0/I(0)$ is

$$
Z_{pore}=\sqrt{RZ}\,\coth\!\big(l\sqrt{R/Z}\big).
$$

For a purely capacitive wall, $Z=1/(i\omega C)$ with capacitance $C>0$ per unit length:

1. As $\omega\to\infty$ (equivalently $l\to\infty$ at fixed $\omega$), $Z_{pore}=\sqrt{R/(\omega C)}\,e^{-i\pi/4}\,(1+o(1))$, so $\arg Z_{pore}\to-\pi/4$.

2. As $\omega\to0$,

$$
Z_{pore}=\frac{1}{i\omega Cl}+\frac{Rl}{3}+O(\omega),
$$

so the Nyquist locus approaches the vertical line $\operatorname{Re}Z=Rl/3$.

## Context

The de Levie model is the canonical description of porous and supercapacitor electrodes, explaining the 45-degree region and the low-frequency capacitive line shifted by one third of the pore resistance in impedance spectra.

## Depends on

None.

## Proof depends on

None.

## Expansion

Eliminating $I$ gives $V''=k^2V$, and the boundary conditions select $V(x)=V_0\cosh(k(l-x))/\cosh(kl)$, whence $I(x)=-V'(x)/R=V_0k\sinh(k(l-x))/(R\cosh(kl))$ and $V_0/I(0)=(R/k)\coth(kl)=\sqrt{RZ}\coth(kl)$. For the capacitive wall $kl=l\sqrt{i\omega RC}$ has argument $\pi/4$, so $\operatorname{Re}(kl)\to\infty$ as $\omega\to\infty$ and $\coth(kl)\to1$, while $\sqrt{RZ}=\sqrt{R/(\omega C)}\,e^{-i\pi/4}$. As $\omega\to0$, $kl\to0$ and the Laurent expansion $\coth w=1/w+w/3+O(w^3)$ gives $\sqrt{RZ}/(kl)=Z/l$, $\sqrt{RZ}\,kl/3=Rl/3$, and a remainder $Rl\,O((kl)^2)=O(\omega)$. Prerequisites: the linear ODE solution with mixed boundary conditions and the principal-branch identity $\sqrt{R/Z}\sqrt{RZ}=R$ under $\operatorname{Re}Z\ge0$.

## Sources

- [R. de Levie, On porous electrodes in electrolyte solutions: I. Capacitance effects, Electrochim. Acta 8 (1963) 751–780](https://doi.org/10.1016/0013-4686%2863%2980042-0)
