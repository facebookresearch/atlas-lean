# Autler-Townes Dressed-State Doublet Theorem

A strong resonant or near-resonant field on one molecular transition splits the dressed levels by the generalized Rabi frequency, so a weak probe on an adjacent transition sees a doublet whose separation and relative intensities are given exactly by the dressed-state mixing angle.

Let $\hbar>0$ and consider levels $|1\rangle,|2\rangle,|3\rangle$ with energies $E_1=0$, $E_2=\hbar\omega_{21}$ and $E_3$. A strong coupling field of frequency $\omega_c>0$ drives $1\leftrightarrow2$ with real Rabi frequency $\Omega>0$ and detuning $\Delta=\omega_c-\omega_{21}$, and does not couple to $|3\rangle$. In the rotating-wave approximation and the frame rotating at $\omega_c$, the $\{|1\rangle,|2\rangle\}$ block is

$$
H_c=\hbar\begin{pmatrix}0&\Omega/2\\ \Omega/2&-\Delta\end{pmatrix}.
$$

Put $R=\sqrt{\Omega^2+\Delta^2}$ and define $\theta\in(0,\pi/2)$ by $\cos2\theta=\Delta/R$ and $\sin2\theta=\Omega/R$ (so $\tan2\theta=\Omega/\Delta$ when $\Delta\ne0$). A weak probe of frequency $\omega_p$ couples $|3\rangle$, initially populated, to $|2\rangle$ only, with dipole matrix element $\mu_{23}\ne0$; assume $E_3<\hbar\omega_c-\frac{\hbar}{2}(\Delta+R)$ so both probe resonance frequencies below are positive.

**Theorem.** (i) $H_c$ has eigenvalues $\lambda_\pm=\frac{\hbar}{2}(-\Delta\pm R)$, separated by $\hbar R$, with eigenvectors $|\pm\rangle$ satisfying $|\langle2|+\rangle|^2=\sin^2\theta$ and $|\langle2|-\rangle|^2=\cos^2\theta$. (ii) In linear response to the probe and in the absence of relaxation, the probe absorption spectrum consists of exactly two lines,

$$
S(\omega_p)=|\mu_{23}|^2\Big(\sin^2\theta\,\delta(\omega_p-\omega_+)+\cos^2\theta\,\delta(\omega_p-\omega_-)\Big),\qquad \omega_\pm=\omega_c+\frac{\lambda_\pm-E_3}{\hbar},
$$

so the components are separated by $\omega_+-\omega_-=\sqrt{\Omega^2+\Delta^2}$ and have intensity ratio $\tan^2\theta$. (iii) At resonance $\Delta=0$ the doublet is symmetric, with separation $\Omega$ and equal intensities; as $\Omega\to0$ at fixed $\Delta\ne0$ the doublet collapses to the single bare line at $\omega_{21}-E_3/\hbar$ with full intensity.

## Context

The Autler-Townes splitting is the basic strong-field signature in molecular spectroscopy: it measures transition dipoles and Rabi frequencies directly, and underlies dressed-state descriptions of electromagnetically induced transparency and strong-field control.

## Depends on

None.

## Proof depends on

None.

## Expansion

Diagonalize the $2\times2$ Hermitian matrix: the eigenvalue equation $\lambda(\lambda+\hbar\Delta)=\hbar^2\Omega^2/4$ gives $\lambda_\pm$, and the eigenvector relation $(\hbar\Omega/2)b=\lambda a$ together with $\Omega^2=R^2-\Delta^2$ yields $|\langle2|\pm\rangle|^2=\frac12(1\mp\Delta/R)$, which equal $\sin^2\theta$ and $\cos^2\theta$ by the half-angle formulas. Returning to the laboratory frame, the $|2\rangle$ component of $|\pm\rangle$ oscillates at total energy $\lambda_\pm+\hbar\omega_c$, and Fermi's golden rule or first-order perturbation theory for the probe transition from $|3\rangle$ gives lines at $\omega_\pm$ with weights $|\mu_{23}|^2|\langle2|\pm\rangle|^2$. The limits in (iii) follow from $\theta\to\pi/4$ at $\Delta=0$ and, for $\Delta>0$, $\theta\to0$ as $\Omega\to0$ (symmetrically for $\Delta<0$). Prerequisites are the rotating-wave reduction of the dipole Hamiltonian, linear-response absorption spectra for time-periodic Hamiltonians, and the dressed-state frame transformation.

## Sources

- [S. H. Autler, C. H. Townes, Stark Effect in Rapidly Varying Fields, Phys. Rev. 100, 703-722 (1955)](https://doi.org/10.1103/PhysRev.100.703)
