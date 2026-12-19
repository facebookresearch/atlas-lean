# Dumcke-Spohn Redfield Positivity Theorem

The non-secular Redfield generator of weak-coupling theory is in general not of GKSL form and can drive density matrices to negative populations, already for a single two-level system in a thermal bath; its secular time average is GKSL and therefore completely positive.

Work in units with $\hbar=1$ and use the notation of the weak-coupling setting: $H_S$ on $\mathbb C^N$, coupling operators $A_\alpha(\omega)$ at Bohr frequencies $\omega$, reservoir correlations $h_{\alpha\nu}$ integrable on $[0,\infty)$, and $\Gamma_{\alpha\nu}(\omega)=\int_0^\infty e^{i\omega t}h_{\alpha\nu}(t)\,dt$. The Redfield generator is

$$
\mathcal R(\rho)=-i[H_S,\rho]+\sum_{\omega,\omega'}\sum_{\alpha,\nu}\Gamma_{\alpha\nu}(\omega)\Big(A_\nu(\omega)\rho A_\alpha(\omega')^{\dagger}-A_\alpha(\omega')^{\dagger}A_\nu(\omega)\rho\Big)+\text{h.c.},
$$

where h.c. denotes the Hermitian conjugate of the double sum. Its secular part $\mathcal R^{\natural}$ keeps only the terms with $\omega=\omega'$; equivalently $\mathcal R^{\natural}=\lim_{T\to\infty}\frac{1}{2T}\int_{-T}^{T}\mathcal U_{-s}(\mathcal R+i[H_S,\cdot])\,\mathcal U_s\,ds-i[H_S,\cdot]$ with $\mathcal U_s(\rho)=e^{-isH_S}\rho e^{isH_S}$.

**Theorem.** (i) $\mathcal R^{\natural}$ is a GKSL generator, so $e^{t\mathcal R^{\natural}}$ is completely positive and trace preserving for all $t\ge 0$. (ii) Let $N=2$, $H_S=\frac{\omega_0}{2}\sigma_z$ with $\omega_0>0$, one coupling operator $A=\sigma_x$, so $A(\omega_0)=\sigma_-$ and $A(-\omega_0)=\sigma_+$, and write $\Gamma(\pm\omega_0)=\frac12\gamma_\pm+iS_\pm$ with $\gamma_\pm\ge 0$, $S_\pm\in\mathbb R$. Then $\mathcal R$ is of GKSL form if and only if $\gamma_+=\gamma_-$ and $S_+=S_-$. If $\gamma_+\ne\gamma_-$ or $S_+\ne S_-$, there are a pure state $\phi$ and a unit vector $\psi\perp\phi$ such that

$$
\langle\psi|\,e^{t\mathcal R}\big(|\phi\rangle\langle\phi|\big)\,|\psi\rangle<0\quad\text{for all sufficiently small }t>0,
$$

so $e^{t\mathcal R}$ is not even positive. In particular this happens for every KMS reservoir at inverse temperature $\beta\in(0,\infty)$ with $\gamma_+>0$, since then $\gamma_-=e^{-\beta\omega_0}\gamma_+\ne\gamma_+$.

## Context

Redfield theory is the workhorse of condensed-phase spectroscopy and exciton transport, and this theorem identifies precisely why its non-secular form can produce unphysical negative populations while the secular (Davies) form cannot.

## Depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)
- [Davies Weak-Coupling Limit Theorem](davies-weak-coupling-limit.md)

## Proof depends on

- [Gorini-Kossakowski-Sudarshan-Lindblad Generator Theorem](gksl-lindblad-generator-theorem.md)
- [Davies Weak-Coupling Limit Theorem](davies-weak-coupling-limit.md)

## Expansion

Collecting terms, $\mathcal R$ equals a commutator with a Hermitian Lamb-shift operator plus $\sum M_{(\omega\nu),(\omega'\alpha)}\big(A_\nu(\omega)\rho A_\alpha(\omega')^{\dagger}-\frac12\{A_\alpha(\omega')^{\dagger}A_\nu(\omega),\rho\}\big)$ with $M=\Gamma(\omega)+\Gamma(\omega')^{*}$ in block form; the secular blocks are $\gamma_{\alpha\nu}(\omega)\succeq 0$ by Bochner's theorem, giving (i). In the qubit model $\sigma_\pm$ are orthonormal traceless matrices, so by GKS uniqueness $\mathcal R$ is GKSL iff the $2\times2$ matrix $M$ with diagonal $\gamma_+,\gamma_-$ and off-diagonal entry $\frac12(\gamma_++\gamma_-)+i(S_+-S_-)$ is positive semidefinite; its determinant is $-\frac14(\gamma_+-\gamma_-)^2-(S_+-S_-)^2$. For $\phi=a|e\rangle+b|g\rangle$ and $\psi=-\bar b|e\rangle+\bar a|g\rangle$ all commutator and anticommutator terms vanish and $\langle\psi|\mathcal R(|\phi\rangle\langle\phi|)|\psi\rangle=\gamma_+|a|^4+\gamma_-|b|^4-2\operatorname{Re}(M_{12}a^2\bar b^2)$, which is negative for suitable $|a|,|b|$ and phases exactly when $|M_{12}|^2>\gamma_+\gamma_-$; a first-order Taylor expansion of $e^{t\mathcal R}$ then gives the negative expectation. Prerequisites are the GKS uniqueness of the Kossakowski matrix, Bochner's theorem, and the KMS relation between $\gamma(\omega)$ and $\gamma(-\omega)$.

## Sources

- [R. Dumcke, H. Spohn, The proper form of the generator in the weak coupling limit, Z. Phys. B 34, 419-422 (1979)](https://doi.org/10.1007/BF01325208)
- [A. G. Redfield, On the Theory of Relaxation Processes, IBM J. Res. Dev. 1, 19-31 (1957)](https://doi.org/10.1147/rd.11.0019)
