# Davies Weak-Coupling Limit Theorem

In the van Hove limit of weak coupling and long times, the reduced dynamics of a finite-level system coupled to a reservoir with integrable correlations converges to a GKSL semigroup whose generator is the secular second-order generator; for a thermal reservoir it obeys detailed balance and fixes the Gibbs state.

Work in units with $\hbar=1$. Let $H_S$ be a self-adjoint operator on $\mathbb C^N$ with spectral projections $P_\varepsilon$ onto its eigenvalues $\varepsilon$; the Bohr frequencies are the differences $\omega=\varepsilon'-\varepsilon$. The reservoir is a quantum system with Hamiltonian $H_R$ and an $e^{itH_R}$-invariant state $\omega_R$. The total Hamiltonian is $H_\lambda=H_S\otimes\mathbf 1+\mathbf 1\otimes H_R+\lambda V$ with $\lambda\in\mathbb R$ and $V=\sum_{\alpha=1}^{m}A_\alpha\otimes B_\alpha$, $A_\alpha=A_\alpha^{\dagger}$ on $\mathbb C^N$, $B_\alpha=B_\alpha^{\dagger}$ bounded with $\omega_R(B_\alpha)=0$. Put $B_\alpha(t)=e^{itH_R}B_\alpha e^{-itH_R}$ and $h_{\alpha\nu}(t)=\omega_R(B_\alpha(t)B_\nu)$, and assume

$$
\int_0^\infty|h_{\alpha\nu}(t)|\,(1+t)^{\epsilon}\,dt<\infty\quad\text{for some }\epsilon>0\text{ and all }\alpha,\beta.
$$

Define $A_\alpha(\omega)=\sum_{\varepsilon'-\varepsilon=\omega}P_\varepsilon A_\alpha P_{\varepsilon'}$, $\gamma_{\alpha\nu}(\omega)=\int_{-\infty}^{\infty}e^{i\omega t}h_{\alpha\nu}(t)\,dt$, $S_{\alpha\nu}(\omega)=\frac{1}{2i}\big(\Gamma_{\alpha\nu}(\omega)-\overline{\Gamma_{\nu\alpha}(\omega)}\big)$ with $\Gamma_{\alpha\nu}(\omega)=\int_0^\infty e^{i\omega t}h_{\alpha\nu}(t)\,dt$, and the secular generator

$$
K(\rho)=-i[H_{LS},\rho]+\sum_{\omega}\sum_{\alpha,\nu}\gamma_{\alpha\nu}(\omega)\Big(A_\nu(\omega)\rho A_\alpha(\omega)^{\dagger}-\frac12\big\{A_\alpha(\omega)^{\dagger}A_\nu(\omega),\rho\big\}\Big),
$$

where $H_{LS}=\sum_{\omega}\sum_{\alpha,\nu}S_{\alpha\nu}(\omega)A_\alpha(\omega)^{\dagger}A_\nu(\omega)$. For a density matrix $\rho$ on $\mathbb C^N$ let $\Lambda^{\lambda}_t(\rho)=\operatorname{tr}_R\big[e^{-itH_\lambda}(\rho\otimes\omega_R)e^{itH_\lambda}\big]$ and $U_t(\rho)=e^{-itH_S}\rho e^{itH_S}$.

**Theorem.** (i) For each $\omega$ the matrix $(\gamma_{\alpha\nu}(\omega))_{\alpha\nu}$ is positive semidefinite, $H_{LS}$ is self-adjoint and commutes with $H_S$, so $K$ is a GKSL generator commuting with $\rho\mapsto[H_S,\rho]$. (ii) For every $\tau_1>0$,

$$
\lim_{\lambda\to 0}\ \sup_{0\le\tau\le\tau_1}\Big\|U_{-\tau/\lambda^{2}}\circ\Lambda^{\lambda}_{\tau/\lambda^{2}}-e^{\tau K}\Big\|=0.
$$

(iii) If moreover $\omega_R$ is a $(\beta,H_R)$-KMS state with $\beta>0$, then $\gamma_{\alpha\nu}(-\omega)=e^{-\beta\omega}\gamma_{\nu\alpha}(\omega)$ for every Bohr frequency, $K$ satisfies the quantum detailed-balance condition with respect to $\rho_\beta=e^{-\beta H_S}/Z$, $Z=\operatorname{tr}e^{-\beta H_S}$, and $K(\rho_\beta)=0$.

## Context

This theorem is the rigorous foundation of weak-coupling master equations used for vibrational and electronic relaxation of molecules in solution: the only consistent long-time Markovian limit is the secular generator, and its thermal fixed point is the Boltzmann distribution.

## Depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)

## Proof depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)

## Expansion

Positivity in (i) follows from Bochner's theorem because $t\mapsto h_{\alpha\nu}(t)$ is a matrix-valued positive-definite function. For (ii) one writes the Dyson series of the interaction-picture reduced dynamics, uses $\omega_R(B_\alpha)=0$ and a cumulant or Nakajima-Zwanzig resummation, and shows that in the rescaled time $\tau=\lambda^2t$ only the second-order term survives; the integrability hypothesis controls all higher terms uniformly on $[0,\tau_1]$. The remaining oscillating factors $e^{i(\omega-\omega')\tau/\lambda^2}$ average to zero by a Riemann-Lebesgue type lemma, which removes all non-secular terms $\omega\ne\omega'$. Part (iii) follows by analytic continuation of $h_{\alpha\nu}$ to the strip given by the KMS condition and the identity $\rho_\beta A_\alpha(\omega)=e^{\beta\omega}A_\alpha(\omega)\rho_\beta$. Prerequisites are Davies' abstract weak-coupling theorem for perturbed contraction semigroups, Bochner's theorem for matrix-valued positive-definite functions, the KMS boundary condition and an averaging lemma for almost periodic functions.

## Sources

- [E. B. Davies, Markovian master equations, Commun. Math. Phys. 39, 91-110 (1974)](https://doi.org/10.1007/BF01608389)
