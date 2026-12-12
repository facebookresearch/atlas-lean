# Kornyshev Lattice-Gas Double-Layer Capacitance: Camel-to-Bell Transition

In the mean-field lattice-gas (Bikerman) Poisson–Boltzmann model, the diffuse-layer capacitance has an explicit closed form; the potential of zero charge is a local maximum when the compacity exceeds 1/3 and a local minimum when it is below 1/3, and the capacitance decays like the inverse square root of the voltage.

Consider a symmetric $1{:}1$ electrolyte (or ionic liquid) occupying $x>0$ next to a planar electrode at $x=0$, with permittivity $\varepsilon>0$, bulk ion number density $c_0>0$ per species, maximal local density $c_{\max}>2c_0$, and compacity $\gamma=2c_0/c_{\max}\in(0,1)$. Let $\psi(x)=e\phi(x)/k_BT$ be the dimensionless potential relative to the bulk, $\lambda_D=\sqrt{\varepsilon k_BT/(2c_0e^2)}$ and $C_D=\varepsilon/\lambda_D$. The lattice-gas ion densities are $c_\pm=c_0e^{\mp\psi}/(1+2\gamma\sinh^2(\psi/2))$, and $\psi$ solves

$$
\lambda_D^2\,\psi''=\frac{\sinh\psi}{1+2\gamma\sinh^2(\psi/2)},\qquad \psi(0)=u,\qquad \psi(x)\to 0,\ \psi'(x)\to 0\ (x\to\infty).
$$

For each $u\in\mathbb{R}$ this problem has a unique monotone solution, the electrode charge density is

$$
\sigma(u)=\operatorname{sgn}(u)\,\frac{2\varepsilon k_BT}{e\lambda_D}\sqrt{\frac{\ln\!\left(1+2\gamma\sinh^2(u/2)\right)}{2\gamma}},
$$

and the differential capacitance $C(u)=(e/k_BT)\,d\sigma/du$ is, with $C(0)=C_D$ by continuity,

$$
C(u)=C_D\,\frac{\cosh(u/2)}{1+2\gamma\sinh^2(u/2)}\sqrt{\frac{2\gamma\sinh^2(u/2)}{\ln\!\left(1+2\gamma\sinh^2(u/2)\right)}}.
$$

Moreover: $C$ is even and smooth with $C(u)=C_D\left(1+\tfrac{1-3\gamma}{8}u^2+O(u^4)\right)$ as $u\to 0$, so $u=0$ is a strict local maximum if $\gamma>1/3$ and a strict local minimum if $\gamma<1/3$; in the latter case $C$ attains its global maximum at a pair of points $\pm u_{\max}$ with $u_{\max}>0$; and $C(u)\sim C_D/\sqrt{2\gamma|u|}$ as $|u|\to\infty$.

## Context

This result explains the bell-shaped and camel-shaped capacitance curves of ionic liquids and concentrated electrolytes, showing that steric crowding alone converts the Gouy–Chapman cosh-growth into an inverse-square-root decay.

## Depends on

None.

## Proof depends on

None.

## Expansion

Multiplying the ODE by $\psi'$ and integrating from $x$ to $\infty$ gives the first integral $\lambda_D^2(\psi')^2=(2/\gamma)\ln(1+2\gamma\sinh^2(\psi/2))$, using $\frac{d}{d\psi}\ln(1+2\gamma\sinh^2(\psi/2))=\gamma\sinh\psi/(1+2\gamma\sinh^2(\psi/2))$; Gauss's law $\sigma=-\varepsilon\phi'(0)$ then yields $\sigma(u)$, and existence and uniqueness follow by integrating the separable first-order equation. Differentiating $\sigma$ in $u$ and simplifying with $d\sinh^2(u/2)/du=\sinh(u/2)\cosh(u/2)$ gives $C(u)$. The small-$u$ expansion uses $\sqrt{X/\ln(1+X)}=1+X/4+O(X^2)$ and $(1+X)^{-1}=1-X+O(X^2)$ with $X=2\gamma\sinh^2(u/2)=\gamma u^2/2+O(u^4)$. For $\gamma<1/3$, $C(0)=C_D$ is a local minimum while $C\to0$ at infinity, so a global maximizer exists away from $0$ and evenness gives the symmetric pair. The large-$|u|$ asymptotics follow from $\sinh^2(u/2)\sim e^{|u|}/4$ and $\ln(1+X)\sim|u|$. Key sub-lemmas: the phase-plane uniqueness of the decaying solution, real-analytic dependence of $C$ near $u=0$ (removable singularity of $\sqrt{X/\ln(1+X)}$), and the asymptotic comparison at infinity.

## Sources

- [A. A. Kornyshev, Double-layer theory in ionic liquids: is it all about the ions?, J. Phys. Chem. B 111 (2007) 5545–5557](https://doi.org/10.1021/jp067857o)
- [M. S. Kilic, M. Z. Bazant, A. Ajdari, Steric effects in the dynamics of electrolytes at large applied voltages. I. Double-layer charging, Phys. Rev. E 75 (2007) 021502](https://doi.org/10.1103/PhysRevE.75.021502)
