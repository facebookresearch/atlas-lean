# Gross-Kohn Linear-Response Dyson Equation

In time-dependent density functional linear response, the interacting density response function equals the Kohn-Sham response dressed by the Coulomb interaction plus the exchange-correlation kernel through a Dyson equation, and its poles are the density-allowed excitation energies.

Consider $N$ electrons in a nondegenerate ground state $\Psi_0$ of $\hat H=\hat T+\hat W+\sum_iv_0(\mathbf r_i)$ with density $n_0$, and suppose $n_0$ is also the density of a nondegenerate Kohn-Sham ground state with potential $v_{s,0}=v_0+v_H[n_0]+v_{xc,0}$. A perturbation $\delta v(\mathbf r,t)$ switched on after $t_0$ induces, to first order, $\delta n(\mathbf r,\omega)=\int\chi(\mathbf r,\mathbf r';\omega)\delta v(\mathbf r',\omega)\,d\mathbf r'$ with the retarded response $\chi$; the Kohn-Sham system has the analogous response $\chi_s$ with respect to $\delta v_s$. Assume the time-dependent exchange-correlation potential $v_{xc}[n](\mathbf r,t)$ (with ground-state initial states) exists for densities near $n_0$ and is differentiable there, with kernel

$$
f_{xc}(\mathbf r,t;\mathbf r',t')=\frac{\delta v_{xc}(\mathbf r,t)}{\delta n(\mathbf r',t')}\Big|_{n_0},
$$

depending on $t-t'$ only, with Fourier transform $f_{xc}(\mathbf r,\mathbf r';\omega)$. Write $v(\mathbf r,\mathbf r')=|\mathbf r-\mathbf r'|^{-1}$ and products as integral-operator compositions.

**Theorem.** (a) For every frequency $\omega$ in the upper half-plane,

$$
\chi(\omega)=\chi_s(\omega)+\chi_s(\omega)\big[v+f_{xc}(\omega)\big]\chi(\omega).
$$

(b) By the Lehmann representation $\chi(\mathbf r,\mathbf r';\omega)=\sum_{m\ne0}\Big[\frac{f_m(\mathbf r)\overline{f_m(\mathbf r')}}{\omega-\Omega_m+i0^+}-\frac{\overline{f_m(\mathbf r)}f_m(\mathbf r')}{\omega+\Omega_m+i0^+}\Big]$ with $\Omega_m=E_m-E_0$ and $f_m(\mathbf r)=\langle\Psi_0|\hat n(\mathbf r)|\Psi_m\rangle$, the poles of $\chi$ are exactly the values $\pm\Omega_m$ with nonvanishing transition density $f_m$.

## Context

This equation is the basis of all linear-response TDDFT calculations of excitation spectra and polarizabilities: the exact many-body response is obtained from the cheap Kohn-Sham response once the kernel is approximated.

## Depends on

None.

## Proof depends on

- [Runge-Gross Theorem](runge-gross-theorem.md)
- [van Leeuwen TDDFT Construction Theorem](van-leeuwen-tddft-construction.md)

## Expansion

By the Runge-Gross and van Leeuwen theorems, the perturbed interacting density is reproduced by a Kohn-Sham system with potential $v_s[n]=v_0+\delta v+v_H[n]+v_{xc}[n]$, so to first order $\delta v_s=\delta v+v\,\delta n+f_{xc}\delta n$. Then $\delta n=\chi_s\delta v_s=\chi_s\delta v+\chi_s(v+f_{xc})\chi\delta v$, and since this holds for all admissible $\delta v$, the operator identity follows. Part (b) follows from first-order time-dependent perturbation theory, which gives the Lehmann sum, and from the fact that a pole of the sum survives exactly when its residue $f_m\otimes\overline{f_m}$ is nonzero. Prerequisites are Kubo linear-response theory for the many-body Hamiltonian, the Fourier analysis of causal kernels, and differentiability of the exchange-correlation potential map, which is a hypothesis here.

## Sources

- E. K. U. Gross and W. Kohn, Local density-functional theory of frequency-dependent linear response, Phys. Rev. Lett. 55 (1985) 2850-2852. [doi:10.1103/PhysRevLett.55.2850](https://doi.org/10.1103/PhysRevLett.55.2850)
