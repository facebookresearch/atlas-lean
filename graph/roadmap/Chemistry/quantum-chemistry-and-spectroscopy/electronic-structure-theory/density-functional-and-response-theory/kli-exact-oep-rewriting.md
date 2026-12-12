# Krieger-Li-Iafrate Exact Rewriting of the OEP Equation

The exact-exchange optimized effective potential equation is equivalent to an explicit formula expressing the potential as an orbital-density-weighted average of orbital potentials plus constants, corrected by orbital-shift terms whose density-weighted sum is a pure divergence; dropping them gives the KLI potential.

Work within one spin channel with $N_\sigma$ real occupied orbitals $\phi_i$ of $h_s=-\tfrac12\nabla^2+v_s$, eigenvalues $\varepsilon_i$, a gap to the unoccupied spectrum, spin density $n_\sigma=\sum_i\phi_i^2>0$, and the exact exchange energy $E_x=-\tfrac12\sum_{i,j}\iint\phi_i(\mathbf r)\phi_j(\mathbf r)\phi_j(\mathbf r')\phi_i(\mathbf r')|\mathbf r-\mathbf r'|^{-1}d\mathbf r\,d\mathbf r'$. Let $u_{xi}=\phi_i^{-1}\delta E_x/\delta\phi_i$ as on the OEP page, so $u_{xi}(\mathbf r)=-\phi_i(\mathbf r)^{-1}\sum_j\phi_j(\mathbf r)\int\phi_j\phi_i|\mathbf r-\mathbf r'|^{-1}d\mathbf r'$. For a real potential $v_x$ put $\bar v_{xi}=\langle\phi_i|v_x|\phi_i\rangle$, $\bar u_{xi}=\langle\phi_i|u_{xi}|\phi_i\rangle$, and define the orbital shifts $\psi_i\perp\phi_i$ by

$$
(h_s-\varepsilon_i)\psi_i=-\big[v_x-u_{xi}-(\bar v_{xi}-\bar u_{xi})\big]\phi_i .
$$

Assume $\phi_i,\psi_i$ are twice differentiable and that $\phi_i\psi_i$, $\psi_i\nabla\phi_i$ and $\phi_i\nabla\psi_i$ decay fast enough that the divergence theorem applies on all of $\mathbb R^3$ and harmonic functions built from them vanish.

**Theorem.** (a) The OEP equation for $v_x$ is equivalent to $\sum_i\phi_i\psi_i=0$, and both are equivalent to

$$
v_x(\mathbf r)=\frac{1}{n_\sigma(\mathbf r)}\sum_{i=1}^{N_\sigma}\phi_i(\mathbf r)^2\Big[u_{xi}(\mathbf r)+\big(\bar v_{xi}-\bar u_{xi}\big)\Big]-\frac{1}{n_\sigma(\mathbf r)}\sum_{i=1}^{N_\sigma}\nabla\cdot\big(\psi_i\nabla\phi_i\big)(\mathbf r),
$$

where $\int\sum_i\nabla\cdot(\psi_i\nabla\phi_i)\,d\mathbf r=0$. (b) The KLI potential is the solution of this equation with the shift term omitted and the constants $\bar v_{xi}$ determined self-consistently by a linear system. If $N_\sigma=1$ in every spin channel, as for a two-electron singlet, the shifts vanish and the KLI potential equals the exact OEP, namely $v_x=u_{x1}$ up to the normalization constant.

## Context

This rewriting explains why the KLI approximation is accurate: it retains the exact orbital-averaged structure and the orbital-dependent constants that produce step-like features as occupations change, while discarding only terms of zero net weight.

## Depends on

- [Optimized Effective Potential Integral Equation](optimized-effective-potential-equation.md)

## Proof depends on

- [Optimized Effective Potential Integral Equation](optimized-effective-potential-equation.md)

## Expansion

Expanding $\psi_i$ in the eigenbasis identifies $\psi_i(\mathbf r)=\int\phi_i(\mathbf r')(v_x-u_{xi})(\mathbf r')G_i(\mathbf r',\mathbf r)\,d\mathbf r'$, so the OEP equation reads $2\sum_i\phi_i\psi_i=0$. Multiplying the shift equation by $\phi_i$, using $(v_s-\varepsilon_i)\phi_i=\tfrac12\nabla^2\phi_i$, and summing gives $\sum_i\tfrac12\nabla\cdot(\psi_i\nabla\phi_i-\phi_i\nabla\psi_i)=-v_xn_\sigma+\sum_i\phi_i^2[u_{xi}+\bar v_{xi}-\bar u_{xi}]$ with no assumption. The displayed formula differs from this identity by $\tfrac12\nabla^2\sum_i\phi_i\psi_i$, so it holds iff $\sum_i\phi_i\psi_i$ is harmonic, which by decay means iff it vanishes. For one orbital per channel, $v_x=u_{x1}+\text{const}$ makes the right side of the shift equation zero. Prerequisites are the reduced-resolvent solution of the shift equation, the divergence theorem with decay, and Liouville's theorem for decaying harmonic functions.

## Sources

- J. B. Krieger, Y. Li and G. J. Iafrate, Construction and application of an accurate local spin-polarized Kohn-Sham potential with integer discontinuity: Exchange-only theory, Phys. Rev. A 45 (1992) 101-126. [doi:10.1103/PhysRevA.45.101](https://doi.org/10.1103/PhysRevA.45.101)
