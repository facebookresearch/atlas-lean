# Wigner Leading-Order Tunneling Correction

The quantum thermal flux through a barrier with imaginary frequency $\omega_b$ exceeds the classical flux by Wigner's factor $1+(\hbar\omega_b/k_BT)^2/24$ to leading order when $\hbar\omega_b\ll k_BT\ll V_0$; for a parabolic barrier the factor is exactly $(u/2)/\sin(u/2)$ with $u=\hbar\omega_b/(k_BT)<2\pi$.

Let a particle of mass $m>0$ move in one dimension in a potential $V$ with a single barrier top at $q^\ddagger$ of height $V_0=V(q^\ddagger)$ and curvature $V''(q^\ddagger)=-m\omega_b^2<0$, $\omega_b>0$. Let $P(E)\in[0,1]$ be the quantum transmission probability at energy $E$, let $\beta=1/(k_BT)>0$, and define the thermal transmission factor (quantum thermal flux divided by the classical flux $e^{-\beta V_0}/(h\beta)$)

$$
\Gamma(\beta)=\beta\int P(E)\,e^{-\beta(E-V_0)}\,dE ,
$$

where the integral runs over the energies of the scattering continuum.

**Statement.** (i) Parabolic barrier: if $V(q)=V_0-\tfrac12m\omega_b^2(q-q^\ddagger)^2$ on $\mathbb{R}$, then $P(E)=\big[1+\exp(-2\pi(E-V_0)/(\hbar\omega_b))\big]^{-1}$ for all $E\in\mathbb{R}$, and for $u=\beta\hbar\omega_b\in(0,2\pi)$

$$
\Gamma(\beta)=\frac{u/2}{\sin(u/2)}=1+\frac{u^2}{24}+\frac{7u^4}{5760}+\cdots ,
$$

a power series convergent for $|u|<2\pi$, with $\Gamma(\beta)>1$; the integral diverges for $u\ge 2\pi$.

(ii) Anharmonic barriers: the order-$\hbar^2$ coefficient is not determined by $\omega_b$ alone. For the symmetric Eckart barrier $V(q)=V_0\,\mathrm{sech}^2((q-q^\ddagger)/L)$ with $\omega_b=\sqrt{2V_0/(mL^2)}$, at fixed $\beta>0$ as $\hbar\to 0^+$,

$$
\Gamma(\beta)=1+\frac{1}{24}\Big(\frac{\hbar\omega_b}{k_BT}\Big)^2\Big(1+\frac{k_BT}{V_0}\Big)+O(\hbar^4).
$$

Wigner's curvature-only factor $1+(\hbar\omega_b/k_BT)^2/24$ is therefore the leading correction only when $k_BT\ll V_0$; in general the $\hbar^2$ coefficient also depends on higher derivatives of $V$ at the barrier top.

## Context

Wigner's correction is the leading quantum correction to transition-state theory and the standard high-temperature tunneling factor in chemical kinetics. It shows that at high temperature quantum effects increase the barrier-crossing flux.

## Depends on

None.

## Proof depends on

None.

## Expansion

For the parabolic barrier the transmission probability follows from the exact parabolic-cylinder solution of the Schrödinger equation, and the thermal integral reduces, after the substitution $y=2\pi(E-V_0)/(\hbar\omega_b)$, to the classical integral $\int_{\mathbb{R}}e^{py}/(1+e^{y})\,dy=\pi/\sin(\pi p)$ for $0<p<1$ with $p=1-u/(2\pi)$; the series is that of $x/\sin x$. For a general barrier one uses either the Wigner–Kirkwood expansion of the flux–side correlation function or uniform semiclassical transmission near the barrier top, noting that for finite-height anharmonic barriers higher derivatives already contribute at order $\hbar^2$ through terms suppressed by $k_BT/V_0$, while energies far below the top contribute only exponentially small terms. Prerequisites include the parabolic-cylinder connection formulas, the semiclassical barrier-top transmission asymptotics with error bounds, and Laplace-type asymptotics for the thermal integral. Note that the factor here normalizes by the classical barrier flux; quantum corrections to the reactant partition function are separate.

## Sources

- [R. P. Bell, The Tunnel Effect in Chemistry, Chapman and Hall (1980), Ch. 2](https://doi.org/10.1007/978-1-4899-2891-7)
- [E. Wigner, Über das Überschreiten von Potentialschwellen bei chemischen Reaktionen, Z. Phys. Chem. B 19 (1932) 203–216](https://doi.org/10.1515/zpch-1932-1920)
