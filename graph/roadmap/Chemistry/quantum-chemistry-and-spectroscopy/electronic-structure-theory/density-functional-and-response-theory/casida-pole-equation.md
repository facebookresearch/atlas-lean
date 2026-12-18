# Casida Pole Equation for TDDFT Excitation Energies

With real Kohn-Sham orbitals and an adiabatic exchange-correlation kernel, the excitation energies of the TDDFT response are the square roots of the eigenvalues of an explicit symmetric matrix built from orbital energy differences and coupling integrals, and its eigenvectors give oscillator strengths.

Work with real spin-orbitals in a finite orbital space: occupied orbitals $\phi_i,\phi_j$ and unoccupied orbitals $\phi_a,\phi_b$ of a Kohn-Sham Hamiltonian, with $\omega_{ia}=\varepsilon_a-\varepsilon_i>0$ for every pair $(i,a)$. Let the kernel be adiabatic, $f_{xc}(\mathbf r,\mathbf r')$ real, symmetric and frequency independent, and define the coupling matrix

$$
K_{ia,jb}=\iint\phi_i(\mathbf r)\phi_a(\mathbf r)\Big[\frac{1}{|\mathbf r-\mathbf r'|}+f_{xc}(\mathbf r,\mathbf r')\Big]\phi_j(\mathbf r')\phi_b(\mathbf r')\,d\mathbf r\,d\mathbf r'
$$

and the real symmetric matrix

$$
\Omega_{ia,jb}=\delta_{ij}\delta_{ab}\,\omega_{ia}^2+2\sqrt{\omega_{ia}}\,K_{ia,jb}\sqrt{\omega_{jb}} .
$$

Assume the products $\phi_i\phi_a$ are linearly independent functions. In this space $\chi_s(\mathbf r,\mathbf r';\omega)=\sum_{ia}\phi_i\phi_a(\mathbf r)\,\frac{2\omega_{ia}}{\omega^2-\omega_{ia}^2}\,\phi_i\phi_a(\mathbf r')$, and $\chi$ is the solution of $\chi=\chi_s+\chi_s(v+f_{xc})\chi$.

**Theorem.** (a) A complex number $\omega\ne0$ is a pole of $\chi(\omega)$ if and only if $\omega^2$ is an eigenvalue of $\Omega$. Explicitly $\chi(\omega)=2\,\Phi\,\omega_{\mathrm d}^{1/2}(\omega^2-\Omega)^{-1}\omega_{\mathrm d}^{1/2}\,\Phi^{\top}$, where $\omega_{\mathrm d}=\operatorname{diag}(\omega_{ia})$ and $\Phi$ maps coefficient vectors to $\sum_{ia}c_{ia}\phi_i\phi_a$. (b) If $\Omega$ is positive definite, the poles are $\pm\Omega_I$ with $\Omega_I=\sqrt{\lambda_I}>0$ for the eigenvalues $\lambda_I$, and for a normalized eigenvector $F_I$ the oscillator strength of excitation $I$ is

$$
f_I=\frac23\sum_{k=1}^3\Big|\sum_{ia}\langle\phi_i|r_k|\phi_a\rangle\sqrt{\omega_{ia}}\,F_{I,ia}\Big|^2 .
$$

## Context

The Casida formulation turns linear-response TDDFT into a Hermitian eigenvalue problem and is the form implemented in essentially all molecular TDDFT codes. With $f_{xc}=0$ it reduces to the random-phase approximation, and its eigenvectors define transition densities.

## Depends on

- [Gross-Kohn Linear-Response Dyson Equation](gross-kohn-response-dyson-equation.md)

## Proof depends on

- [Gross-Kohn Linear-Response Dyson Equation](gross-kohn-response-dyson-equation.md)

## Expansion

Write $\chi_s=\Phi D(\omega)\Phi^{\top}$ with $D=\operatorname{diag}(2\omega_{ia}/(\omega^2-\omega_{ia}^2))$; the Dyson equation then gives $\chi=\Phi(D^{-1}-K)^{-1}\Phi^{\top}$, where $K=\Phi^{\top}(v+f_{xc})\Phi$ is the coupling matrix. The identity $D^{-1}-K=\tfrac12\omega_{\mathrm d}^{-1/2}(\omega^2-\Omega)\omega_{\mathrm d}^{-1/2}$ yields the displayed form, and linear independence of the products prevents residues from cancelling, giving (a). For (b), the residue at $\Omega_I$ yields the transition density $\Phi\,\omega_{\mathrm d}^{1/2}F_I/\sqrt{\Omega_I}$, and $f_I=\tfrac23\Omega_I\sum_k|\langle0|\hat r_k|I\rangle|^2$ gives the formula. Prerequisites are the finite-dimensional resolvent calculus, the equivalence with the $(A,B)$ linear-response problem via $A-B=\omega_{\mathrm d}$ and $A+B=\omega_{\mathrm d}+2K$, and the definition of oscillator strengths from dipole residues.

## Sources

- M. E. Casida, Time-dependent density functional response theory for molecules, in Recent Advances in Density Functional Methods, Part I, World Scientific (1995) 155-192. [doi:10.1142/9789812830586_0005](https://doi.org/10.1142/9789812830586_0005)
- M. Petersilka, U. J. Gossmann and E. K. U. Gross, Excitation energies from time-dependent density-functional theory, Phys. Rev. Lett. 76 (1996) 1212-1215. [doi:10.1103/PhysRevLett.76.1212](https://doi.org/10.1103/PhysRevLett.76.1212)
