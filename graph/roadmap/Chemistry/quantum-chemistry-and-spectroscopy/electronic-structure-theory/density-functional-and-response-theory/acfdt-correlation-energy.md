# Adiabatic-Connection Fluctuation-Dissipation Formula

The exact correlation energy equals a coupling-constant and imaginary-frequency integral of the Coulomb-weighted difference between the interacting and Kohn-Sham density response functions; inserting the random-phase response gives the RPA correlation energy.

Use the setting and hypotheses of the adiabatic connection for a finite $N$-electron system with density $n$: for each $\lambda\in[0,1]$, $n$ is the density of a nondegenerate ground state $\Psi_\lambda$ of $\hat H_\lambda=\hat T+\lambda\hat W+\sum_iv_\lambda(\mathbf r_i)$, with $v_0=v_s$ the Kohn-Sham potential, so $\Psi_0=\Phi$ is the Kohn-Sham determinant. Let $\chi_\lambda(\mathbf r,\mathbf r';\omega)$ be the retarded density-density response function of $\hat H_\lambda$ in $\Psi_\lambda$, continued analytically to $\omega=iu$ with $u>0$, so that by the Lehmann representation, with $\Omega_m=E^\lambda_m-E^\lambda_0>0$ and $f_m(\mathbf r)=\langle\Psi_\lambda|\hat n(\mathbf r)|m\rangle$,

$$
\chi_\lambda(\mathbf r,\mathbf r';iu)=\sum_{m\ne0}\left[\frac{f_m(\mathbf r)\overline{f_m(\mathbf r')}}{iu-\Omega_m}-\frac{\overline{f_m(\mathbf r)}f_m(\mathbf r')}{iu+\Omega_m}\right].
$$

Write $\operatorname{Tr}[vA]=\iint|\mathbf r-\mathbf r'|^{-1}A(\mathbf r,\mathbf r')\,d\mathbf r\,d\mathbf r'$ and assume the integrals below converge absolutely. Define $E_x[n]=\langle\Phi|\hat W|\Phi\rangle-U[n]$ and $E_c[n]=E_{xc}[n]-E_x[n]$.

**Theorem.**

$$
E_c[n]=-\frac{1}{2\pi}\int_0^1d\lambda\int_0^\infty du\ \operatorname{Tr}\Big[v\big(\chi_\lambda(iu)-\chi_0(iu)\big)\Big].
$$

If $\chi_\lambda$ is replaced by the random-phase response $\chi^{\mathrm{RPA}}_\lambda=\chi_0+\lambda\chi_0v\chi^{\mathrm{RPA}}_\lambda$, the $\lambda$-integral can be done in closed form and gives

$$
E^{\mathrm{RPA}}_c=\frac{1}{2\pi}\int_0^\infty du\ \operatorname{Tr}\Big[\ln\big(1-\chi_0(iu)v\big)+\chi_0(iu)v\Big],
$$

where the logarithm is well defined because $\chi_0(iu)$ is negative semidefinite, so $1-\chi_0(iu)v$ is similar to a positive operator.

## Context

This formula is the exact starting point of RPA and beyond-RPA correlation methods, which capture dispersion interactions that semilocal functionals miss. It expresses ground-state correlation entirely through linear-response quantities.

## Depends on

- [Adiabatic Connection Formula for Exchange-Correlation Energy](adiabatic-connection-formula.md)

## Proof depends on

- [Adiabatic Connection Formula for Exchange-Correlation Energy](adiabatic-connection-formula.md)

## Expansion

The zero-temperature fluctuation-dissipation theorem, obtained by integrating the Lehmann representation along the imaginary axis, gives for the symmetric part $\langle\hat n(\mathbf r)\hat n(\mathbf r')\rangle-n(\mathbf r)n(\mathbf r')=-\pi^{-1}\int_0^\infty\chi_\lambda(\mathbf r,\mathbf r';iu)\,du$; the antisymmetric remainder drops out against the symmetric Coulomb kernel. Since $P_\lambda=\langle\hat n\hat n\rangle-n\,\delta$, the adiabatic-connection formula expresses $E_{xc}$ through $\chi_\lambda$ plus a divergent self-term $-\tfrac12\iint n\delta/|\mathbf r-\mathbf r'|$; the same expression at $\lambda=0$ gives $E_x$, and subtracting cancels the self-term. For RPA, $\int_0^1\operatorname{Tr}[(1-\lambda A)^{-1}A]\,d\lambda=-\operatorname{Tr}\ln(1-A)$ with $A=\chi_0v$. Prerequisites are the Lehmann representation with continuum states, a regularized statement of the cancellation of self-interaction terms, and trace-class or Hilbert-Schmidt bounds for $\chi_\lambda v$.

## Sources

- D. C. Langreth and J. P. Perdew, Exchange-correlation energy of a metallic surface: Wave-vector analysis, Phys. Rev. B 15 (1977) 2884-2901. [doi:10.1103/PhysRevB.15.2884](https://doi.org/10.1103/PhysRevB.15.2884)
- F. Furche, Molecular tests of the random phase approximation to the exchange-correlation energy functional, Phys. Rev. B 64 (2001) 195120. [doi:10.1103/PhysRevB.64.195120](https://doi.org/10.1103/PhysRevB.64.195120)
