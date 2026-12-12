# Gutzwiller Trace Formula

For a Hamiltonian system whose periodic orbits on an energy shell are nondegenerate, the smoothed quantum density of states near that energy equals a Weyl volume term plus a sum over periodic orbits weighted by period, stability determinant and Maslov phase, up to lower-order errors.

Let $d\ge2$, $0<\hbar\le1$, and let $H_\hbar=-\frac{\hbar^2}{2}\Delta+V$ on $L^2(\mathbb{R}^d)$ with $V\in C^\infty(\mathbb{R}^d;\mathbb{R})$ and classical Hamiltonian $h(q,p)=\tfrac12|p|^2+V(q)$. Let $E\in\mathbb{R}$ and $\delta>0$ be such that $h^{-1}([E-\delta,E+\delta])$ is compact and $\nabla h\neq0$ on $\Sigma_E=h^{-1}(E)$. Let $\chi\in C_c^\infty((E-\delta,E+\delta))$ with $\chi=1$ near $E$, and let $g\in\mathcal{S}(\mathbb{R})$ with Fourier transform $\hat g(t)=\int g(s)e^{-ist}\,ds$ in $C_c^\infty(\mathbb{R})$. For small $\hbar$ the spectrum of $H_\hbar$ in $(E-\delta,E+\delta)$ consists of eigenvalues $E_j(\hbar)$, and the smoothed spectral sum is $\Sigma_\hbar(g)=\mathrm{Tr}\bigl[\chi(H_\hbar)\,g\bigl((E-H_\hbar)/\hbar\bigr)\bigr]$.

For a periodic orbit $\gamma\subset\Sigma_E$ (repetitions included) let $T_\gamma>0$ be its period, $T_\gamma^{\#}$ its primitive period, $S_\gamma=\oint_\gamma p\cdot dq$ its action, $P_\gamma$ its linearized Poincare map on a transversal section in $\Sigma_E$ (a $2(d-1)\times2(d-1)$ symplectic matrix) and $\mu_\gamma$ its Maslov index. Assume that every periodic orbit with period in $\mathrm{supp}\,\hat g$ is nondegenerate, $\det(I-P_\gamma)\neq0$; then there are finitely many.

(i) If $\mathrm{supp}\,\hat g\subset(-T_0,T_0)$, where $T_0$ is the minimal period of periodic orbits on $\Sigma_E$, then

$$
\Sigma_\hbar(g)=(2\pi)^{-d}\hbar^{1-d}\,\hat g(0)\int_{\Sigma_E}\frac{d\sigma}{|\nabla h|}+O(\hbar^{2-d}).
$$

(ii) If $\mathrm{supp}\,\hat g\subset(0,\infty)$, then

$$
\Sigma_\hbar(g)=\frac{1}{2\pi}\sum_{\gamma:\ T_\gamma\in\mathrm{supp}\,\hat g}\hat g(T_\gamma)\,\frac{T_\gamma^{\#}\,e^{iS_\gamma/\hbar-i\pi\mu_\gamma/2}}{|\det(I-P_\gamma)|^{1/2}}+O(\hbar).
$$

Formally, (i) and (ii) together say that the density of states is $\bar\rho(E)+\frac{1}{\pi\hbar}\sum_\gamma\frac{T_\gamma^{\#}\cos(S_\gamma/\hbar-\pi\mu_\gamma/2)}{|\det(I-P_\gamma)|^{1/2}}$, where $\bar\rho$ is the Weyl (Thomas-Fermi) term; this unsmoothed sum does not converge in general for chaotic systems.

## Context

The Gutzwiller trace formula connects quantum spectra to classical periodic orbits, explaining long-period recurrences in molecular spectra, periodic-orbit assignments of highly excited vibrational states, and spectral statistics of classically chaotic molecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing $g((E-H_\hbar)/\hbar)=\frac{1}{2\pi}\int\hat g(t)e^{it(E-H_\hbar)/\hbar}\,dt$ reduces the problem to the trace of the propagator $e^{-itH_\hbar/\hbar}$ tested against $\hat g$. One represents the propagator as a semiclassical Fourier integral operator (for instance via coherent states or the Herman-Kluk construction) and applies stationary phase in the trace variables and time: the critical set consists of the zero-time contribution, which gives the Weyl term, and of the periodic orbits of period in $\mathrm{supp}\,\hat g$, each contributing a nondegenerate stationary-phase term whose Hessian determinant is $\det(I-P_\gamma)$ and whose signature yields the Maslov index. Paul and Uribe implement this through the propagation of coherent wave packets around periodic orbits. Prerequisites include semiclassical functional calculus, Fourier integral operators, stationary phase with Morse-Bott critical manifolds, the Poincare map and Maslov index of periodic orbits, and trace-class estimates.

## Sources

- [M. C. Gutzwiller, Periodic Orbits and Classical Quantization Conditions, J. Math. Phys. 12, 343-358 (1971)](https://doi.org/10.1063/1.1665596)
- [T. Paul, A. Uribe, The Semi-classical Trace Formula and Propagation of Wave Packets, J. Funct. Anal. 132, 192-249 (1995)](https://doi.org/10.1006/jfan.1995.1105)
