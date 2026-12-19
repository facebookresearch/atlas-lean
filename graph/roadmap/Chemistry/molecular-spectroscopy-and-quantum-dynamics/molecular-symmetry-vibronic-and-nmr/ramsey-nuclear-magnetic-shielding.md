# Ramsey Theory of Nuclear Magnetic Shielding

To second order in perturbation theory, the shielding tensor of a nucleus in a closed-shell molecule is the sum of a diamagnetic ground-state expectation value and a paramagnetic sum over excited states; the total is independent of the gauge origin for exact eigenstates, though the two parts are not.

Consider $N_e$ electrons (charge $-e$, mass $m$) with Hamiltonian $H_0=\sum_k p_k^2/2m+V$, $V$ a multiplicative potential, having a nondegenerate real singlet ground state $|0\rangle$ of energy $E_0$ and excited eigenstates $|n\rangle$ with $E_n>E_0$. A uniform field $B$ with vector potential $\tfrac12B\times(r-O)$ about a gauge origin $O$ and a nuclear moment $m_N$ at $R_N$ with $A_N=\tfrac{\mu_0}{4\pi}m_N\times(r-R_N)/|r-R_N|^3$ are added by $p_k\mapsto p_k+eA(r_k)$. Write $r_k$ for $r_k-O$, $r_{kN}=r_k-R_N$, $L_k=r_k\times p_k$, $L_{kN}=r_{kN}\times p_k$. Define $\sigma$ by $E=E_0-m_N\cdot B+m_N\cdot\sigma B+\dots$, that is $\sigma_{\alpha\beta}=\partial^2E/\partial m_{N\alpha}\partial B_\beta$ at zero fields. Then $\sigma=\sigma^d+\sigma^p$ with

$$
\sigma^d_{\alpha\beta}=\frac{\mu_0e^2}{8\pi m}\Big\langle0\Big|\sum_k\frac{(r_k\cdot r_{kN})\delta_{\alpha\beta}-r_{k\alpha}r_{kN,\beta}}{|r_{kN}|^3}\Big|0\Big\rangle,
$$

$$
\sigma^p_{\alpha\beta}=-\frac{\mu_0e^2}{8\pi m^2}\sum_{n\neq0}\frac{\langle0|\sum_kL_{kN,\alpha}|r_{kN}|^{-3}|n\rangle\langle n|\sum_kL_{k\beta}|0\rangle+\mathrm{c.c.}}{E_n-E_0},
$$

the sum including continuum states, assumed convergent. If $|0\rangle$ and $\{|n\rangle\}$ are exact eigenstates of $H_0$, then $\sigma$ is unchanged under $O\mapsto O+d$ for every $d\in\mathbb{R}^3$, while $\sigma^d$ and $\sigma^p$ separately change.

## Context

Ramsey's formula is the foundation of the theory of chemical shifts, separating electron-cloud diamagnetic shielding from the field-induced mixing of excited states that dominates shifts of heavier nuclei.

## Depends on

None.

## Proof depends on

None.

## Expansion

Expand $(p+eA)^2/2m$: the cross term between $A_B$ and $A_N$ in $e^2A^2/2m$ gives $\sigma^d$ by first-order perturbation theory, and the linear terms $\tfrac{e}{2m}B\cdot L$ and $\tfrac{\mu_0e}{4\pi m}m_N\cdot L_N/r_N^3$ give $\sigma^p$ by second-order perturbation theory, with spin terms vanishing for a singlet. For gauge invariance, a shift $d$ changes $L_k$ by $-d\times p_k$; the hypervirial identity $p_k=\tfrac{im}{\hbar}[H_0,r_k]$ and completeness turn the change of $\sigma^p$ into an expectation value that cancels the change of $\sigma^d$. Prerequisites are rigorous second-order perturbation theory for magnetic Schrodinger operators (Hellmann-Feynman with unbounded perturbations), convergence of the sum over states via the reduced resolvent, and the hypervirial relation on operator domains.

## Sources

- N. F. Ramsey, Magnetic Shielding of Nuclei in Molecules, Phys. Rev. 78, 699-703 (1950), [doi:10.1103/PhysRev.78.699](https://doi.org/10.1103/PhysRev.78.699)
