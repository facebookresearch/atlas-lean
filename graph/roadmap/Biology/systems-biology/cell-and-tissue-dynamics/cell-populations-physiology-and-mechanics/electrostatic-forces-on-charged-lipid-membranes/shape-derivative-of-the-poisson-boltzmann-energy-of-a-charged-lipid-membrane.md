# Shape derivative of the Poisson–Boltzmann energy of a membrane with mobile charged lipids

**Setting.** A domain $\Omega\subset\mathbb R^3$ is split into solvent $\Omega_s$, membrane $\Omega_m$ (a lipid bilayer bounded by surfaces $\Gamma_e,\Gamma_c$) and protein $\Omega_p$, with dielectric constants $\varepsilon_s,\varepsilon_m,\varepsilon_p$. Fixed charges have density $f$, $\chi_s$ is the indicator of the solvent, and the mobile ions contribute $B(\phi)=\beta^{-1}\sum_jc_j^\infty(e^{-\beta q_j\phi}-1)$, with $\beta=1/(k_BT)$. Charged lipids of charge $q_l$ are distributed on the membrane surfaces $\Gamma$ with density

$$\rho[\Gamma]=\frac{C\,\gamma'(\phi)}{\beta q_l\int_\Gamma\gamma(\phi)\,dS},$$

for a given smooth function $\gamma$ and constant $C$. With $\gamma(\phi)=e^{-q_l\beta\phi}$ and $C=-N$, where $N=\int_\Gamma\rho\,dS$ is the total number of charged lipids, this gives $\rho=N e^{-q_l\beta\phi}/\int_\Gamma e^{-q_l\beta\phi}\,dS$, the Boltzmann distribution, which is the zero-flux steady state with total mass $N$ of the surface electrodiffusion equation $\partial_t\rho=\nabla_s\cdot(D\nabla_s\rho+D\beta q_l\rho\nabla_s\phi)$. The source's sentence after (2.5) takes $\gamma(\phi)=-e^{-q_l\beta\phi}$ and $C=\int_\Gamma\rho\,dS$; with that choice the formula above gives $\int_\Gamma\rho\,dS=-C$ and the logarithm in $G$ below has a negative argument, so the page corrects the sign. The source's (2.6) also omits the factor $\beta$ in the drift term, which the Boltzmann factor $e^{-q_l\beta\phi}$ requires.

**Theorem.**

1. *(Variational principle.)* Let

$$G[\Gamma;\phi]=\int_\Omega\Big[-\frac\varepsilon2|\nabla\phi|^2+f\phi-\chi_sB(\phi)\Big]d\Omega+\frac C\beta\ln\Big(\frac{\int_\Gamma\gamma(\phi)\,dS}{\int_\Gamma dS}\Big)$$

on $H^1_g(\Omega)=\{\phi\in H^1(\Omega):\phi=g\text{ on }\partial\Omega\}$. For the Boltzmann distribution, $\gamma(\phi)=e^{-q_l\beta\phi}$ and $C=-N$ with $N>0$, $G[\Gamma;\cdot]$ has a unique maximizer $\psi_0$, which is its unique critical point. This $\psi_0$ is the weak solution of the nonlinear Poisson–Boltzmann problem

$$\nabla\cdot(\varepsilon\nabla\phi)-\chi_sB'(\phi)=-f,\qquad \varepsilon_s\partial_n\phi^s=\varepsilon_m\partial_n\phi^m-\rho[\Gamma]q_l\ \text{on }\Gamma_e,\Gamma_c,$$

with continuity of $\phi$ across interfaces, flux continuity on the protein surface, and $\phi=g$ on $\partial\Omega$. Set $G[\Gamma]=G[\Gamma;\psi_0]$. (The source’s Theorem 2.1 and its proof state item 1 for every smooth $\gamma$ and constant $C$. In that generality it fails: for $\gamma(\phi)=\exp(e^{\phi^2})$ and $C>0$, $G[\Gamma;\cdot]$ is unbounded above on $H^1_g(\Omega)$, so it has no maximizer.)
2. *(Surface transformation.)* Deform the membrane surfaces by the flow $T_t$ ($dx/dt=V(x)$, $x(0)=X$) of a smooth velocity field $V\in C^\infty(\mathbb R^3,\mathbb R^3)$ that vanishes outside a small neighbourhood of the membrane surface: $V(X)=0$ if $\operatorname{dist}(X,\Gamma)>d$, for some $d>0$ with $d<\frac12\min\big[\operatorname{dist}(\Gamma_e,\partial\Omega),\operatorname{dist}(\Gamma_c,\operatorname{supp}f)\big]$ (the source's (3.2)). The surface Jacobian $J_s$ satisfies $\frac{dJ_s}{dt}\big|_{t=0}=\nabla_s\cdot V$, and $\int_\Gamma\nabla_s\cdot F\,dS=0$ for continuous tangential fields $F$ on a closed surface.
3. *(Electrostatic force.)* For $\gamma$ and $C$ as in item 1 and $V$ and $d$ as in item 2, if $f\in H^1(\Omega)$, the shape derivative of $G[\Gamma]$ in direction $V$ is

$$\delta_\Gamma G[\Gamma]=\int_\Gamma\Big(\frac{\varepsilon_s}{2}|\nabla\psi_0^s|^2-\frac{\varepsilon_m}{2}|\nabla\psi_0^m|^2+\varepsilon_m(\nabla\psi_0^m\cdot n)^2-\varepsilon_m(\nabla\psi_0^s\cdot n)(\nabla\psi_0^m\cdot n)+B(\psi_0)+q_l\rho[\Gamma](\nabla\psi_0^s\cdot n)+\frac C\beta\,\kappa\Big(\frac{\gamma(\psi_0)}{\int_\Gamma\gamma(\psi_0)\,dS}-\frac{1}{\int_\Gamma dS}\Big)\Big)(V\cdot n)\,dS,$$

where $\kappa=\nabla_s\cdot n$ is the surface divergence of the unit normal $n$ (the sum of the principal curvatures of $\Gamma$). (The source's (3.44) omits the last, curvature term: passing from its (3.41) to (3.43) it applies item 2's identity to the fields $V$ and $V\gamma(\psi_0)$, which are not tangential; for a $C^1$ field $F$ on a closed surface, $\int_\Gamma\nabla_s\cdot F\,dS=\int_\Gamma\kappa\,(F\cdot n)\,dS$, and this yields the term.) By the Hadamard–Zolésio structure theorem it depends only on the normal component $V\cdot n$. The normal force density $F_n$ on the charged membrane surface is defined by $\delta_\Gamma G[\Gamma]=-\int_\Gamma F_n\,(V\cdot n)\,dS$ (the source's (3.14)), so $F_n$ is minus the integrand above; the source's (3.15) gives $F_n$ without the curvature term.
4. *(Consistency.)* The electrostatic part $F_n^{\rm el}=F_n+\frac C\beta\,\kappa\big(\frac{\gamma(\psi_0)}{\int_\Gamma\gamma(\psi_0)\,dS}-\frac{1}{\int_\Gamma dS}\big)$ of $F_n$, which is the source's (3.15), equals the jump across the membrane surface of the normal component of the Maxwell stress tensor $M=\varepsilon E\otimes E-\frac\varepsilon2|E|^2I-\chi_sB(\psi)I$, where $E=-\nabla\psi$.

## Expansion

The logarithmic surface term is chosen so that its first variation is $\int_\Gamma\rho[\Gamma]q_l\psi\,dS$. This reproduces the jump condition created by the surface charge, so maximizing $G$ is equivalent to solving the Poisson–Boltzmann problem. For the Boltzmann distribution the surface term is $-N/\beta$ times the convex functional $\phi\mapsto\ln\int_\Gamma e^{-q_l\beta\phi}\,dS$, up to a constant, so $G[\Gamma;\cdot]$ is strictly concave, and its maximizer, which exists by the direct method, is its only critical point. The shape derivative is computed by pulling the energy back to the reference configuration with the flow of $V$. The volume Jacobian contributes $\nabla\cdot V$, the surface Jacobian contributes $\nabla_s\cdot V$, and the material derivative of $\psi_0$ drops out because $\psi_0$ is a critical point. The surface-divergence identity removes the tangential terms, and its form $\int_\Gamma\nabla_s\cdot F\,dS=\int_\Gamma\kappa\,(F\cdot n)\,dS$ for non-tangential fields produces the curvature term. The resulting force density can be coupled to elastic (Helfrich-type) membrane energies in electromechanical models of protein–membrane interactions, with the lipid distribution entering through the $q_l\rho\,\partial_n\psi^s$ term.

These are the variational theorem (Section 2), the surface-transformation theorem and lemma (Section 3.2), the shape-derivative theorem (Section 3.3) and the Maxwell-stress equivalence (Section 4) of the source.

## Sources

- M. Mikucki, Y. C. Zhou, "Electrostatic forces on charged surfaces of bilayer lipid membranes", arXiv:1301.1104 (2013). <https://doi.org/10.48550/arXiv.1301.1104>
