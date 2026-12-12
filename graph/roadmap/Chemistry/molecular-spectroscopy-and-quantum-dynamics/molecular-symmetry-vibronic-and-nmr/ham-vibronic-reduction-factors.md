# Ham Vibronic Reduction Factors

In the linear $E\otimes e$ Jahn-Teller system, electronic operators restricted to a vibronic doublet with $j=\pm\tfrac12$ are their electronic forms scaled by reduction factors $p$ ($A_2$ type) and $q$ ($E$ type), and these satisfy exactly $q=(1+p)/2$.

Let the electronic doublet be spanned by real states $|\theta\rangle,|\varepsilon\rangle$ and the $e$ vibration by mass-weighted coordinates $(Q_\theta,Q_\varepsilon)$ with frequency $\omega>0$ ($\hbar=1$). The linear Jahn-Teller Hamiltonian is

$$
H=\tfrac12\left(P_\theta^2+P_\varepsilon^2+\omega^2Q_\theta^2+\omega^2Q_\varepsilon^2\right)\mathbf 1+k\left(Q_\theta\,\sigma_z+Q_\varepsilon\,\sigma_x\right),\qquad k\in\mathbb R,
$$

with Pauli matrices in the basis $(|\theta\rangle,|\varepsilon\rangle)$. The operator $\sigma_y$ is the electronic $A_2$ operator and $(\sigma_z,\sigma_x)$ the $E$ pair. $H$ commutes with $J=L+\tfrac12\sigma_y$, where $L$ is the vibrational angular momentum in the $(Q_\theta,Q_\varepsilon)$ plane, and $J$ has half-odd-integer eigenvalues. Let $\Psi_{1/2}$ be a normalized eigenstate of $H$ with $J=\tfrac12$ and $\Psi_{-1/2}$ its image under the reflection symmetry $Q_\varepsilon\mapsto-Q_\varepsilon$ combined with complex conjugation (so it has $J=-\tfrac12$ and the same energy). Then there are real numbers $p,q$ such that, for $O\in\{\sigma_y\}$ and $O\in\{\sigma_z,\sigma_x\}$ respectively,

$$
\langle\Psi_m|O|\Psi_{m'}\rangle=p\,\langle m|O|m'\rangle_{\mathrm{el}},\qquad \langle\Psi_m|O|\Psi_{m'}\rangle=q\,\langle m|O|m'\rangle_{\mathrm{el}},
$$

where $|\pm\tfrac12\rangle_{\mathrm{el}}$ are the eigenvectors of $\sigma_y$ with eigenvalues $\pm1$ (suitably phased), and

$$
q=\frac{1+p}{2},\qquad -1\le p\le1 .
$$

Moreover $p\to1$ as $k\to0$ and $p\to0$ as $|k|\to\infty$ for the ground doublet, so $q\to1$ and $q\to\tfrac12$ in these limits.

## Context

Ham's reduction factors explain the partial quenching of orbital angular momentum and spin-orbit splittings observed in EPR spectra of Jahn-Teller ions, without solving the vibronic problem explicitly.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the $\sigma_y$ eigenbasis $|\pm\rangle$ the coupling flips $\sigma_y$ by $\mp2$ while changing $L$ by $\pm1$, so $J$ is conserved and $\Psi_{1/2}=\sum_n a_n|L{=}0,n\rangle|+\rangle+\sum_nb_n|L{=}1,n\rangle|-\rangle$. With $P=\sum_n|a_n|^2$, one finds $p=2P-1$, and since the reflection partner has the same radial coefficients, the $E$-type matrix element $\langle\Psi_{-1/2}|\sigma_-|\Psi_{1/2}\rangle$ equals $P$, so $q=P$ and $q=(1+p)/2$. The weak-coupling limit is first-order perturbation theory; the strong-coupling limit $P\to\tfrac12$ uses the adiabatic trough solution with half-integer pseudorotation. Prerequisites are the angular-momentum decomposition of the two-dimensional oscillator, Wigner-Eckart for $C_{3v}$ or $SO(2)\rtimes\mathbb Z_2$, and strong-coupling asymptotics of the $E\otimes e$ ground state.

## Sources

- F. S. Ham, Dynamical Jahn-Teller Effect in Paramagnetic Resonance Spectra: Orbital Reduction Factors and Partial Quenching of Spin-Orbit Interaction, Phys. Rev. 138, A1727-A1740 (1965), [doi:10.1103/PhysRev.138.A1727](https://doi.org/10.1103/PhysRev.138.A1727)
