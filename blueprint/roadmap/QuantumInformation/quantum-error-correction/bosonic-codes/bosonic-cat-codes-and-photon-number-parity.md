# Bosonic cat codes and photon-number parity

A bosonic cat code encodes a qubit into orthogonal definite-parity superpositions of coherent states $|\alpha e^{i\theta_k}\rangle$ ($\alpha > 0$) in a single harmonic oscillator: two-component cat codes encode in even/odd photon-number parity against dephasing, while four-component cat codes encode in $n \equiv 0, 2 \pmod 4$ so that single-photon loss flips the global photon-number parity as an error syndrome.

Let $\mathcal{H} = \ell^2(\mathbb{N})$ be a single bosonic mode with photon-number operator $\hat{n} = a^\dagger a$, parity operator $\Pi = e^{i\pi \hat{n}} = (-1)^{\hat{n}}$, and coherent states $|\alpha\rangle$ ($\alpha > 0$).

**(1)** (Two-component cat states) For $\alpha > 0$, the even and odd cat states are

$$
|\mathcal{C}_\alpha^{\pm}\rangle = \frac{|\alpha\rangle \pm |-\alpha\rangle}{\sqrt{2(1 \pm e^{-2\alpha^2})}},
$$

which are orthonormal ($\langle \mathcal{C}_\alpha^{+} | \mathcal{C}_\alpha^{-} \rangle = 0$) and supported exclusively on even ($+$) and odd ($-$) Fock numbers respectively. The complementary computational basis $|\pm\rangle_{\mathrm{cat}} = (|\mathcal{C}_\alpha^+\rangle \pm |\mathcal{C}_\alpha^-\rangle)/\sqrt{2}$ approaches $|\pm\alpha\rangle$ exponentially as $\alpha \to \infty$.

**(2)** (Four-component photon-loss cat code, Leghtas et al. 2013; Mirrahimi et al. 2014) For $\alpha > 0$, define the orthogonal even-parity codewords supported on $n \equiv 0 \pmod 4$ and $n \equiv 2 \pmod 4$:

$$
|0_L\rangle = \mathcal{N}_0 \bigl(|\mathcal{C}_\alpha^{+}\rangle + |\mathcal{C}_{i\alpha}^{+}\rangle\bigr), \qquad |1_L\rangle = \mathcal{N}_1 \bigl(|\mathcal{C}_\alpha^{+}\rangle - |\mathcal{C}_{i\alpha}^{+}\rangle\bigr),
$$

with normalizing factors $\mathcal{N}_0, \mathcal{N}_1 > 0$. Because $a|0_L\rangle$ and $a|1_L\rangle$ lie in the odd-parity eigenspace $\Pi = -1$ ($n \equiv 3, 1 \pmod 4$), measuring $\Pi$ detects a single-photon loss without distinguishing logical states.

## Expansion

Derived here, not stated in a cited source: $\langle \mathcal{C}_\alpha^+ | \mathcal{C}_{i\alpha}^+ \rangle = \cos(\alpha^2)/\cosh(\alpha^2) \in (-1, 1)$ for all $\alpha > 0$, since $|\cos(\alpha^2)| \le 1 < \cosh(\alpha^2)$, so $\mathcal{N}_0 = (2(1 + \cos(\alpha^2)/\cosh(\alpha^2)))^{-1/2}$ and $\mathcal{N}_1 = (2(1 - \cos(\alpha^2)/\cosh(\alpha^2)))^{-1/2}$.

## Depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)
- [Orthonormality of harmonic oscillator eigenstates](../../../Physics/quantum-mechanics/harmonic-oscillator-eigenstates/eigenstates-orthonormal-of-one-dim.md)

## Proof depends on

- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Sources

- P. T. Cochrane, G. J. Milburn and W. J. Munro, *Macroscopically distinct quantum-superposition states as a bosonic code for amplitude damping*, Phys. Rev. A 59 (1999), 2631–2634. <https://doi.org/10.1103/PhysRevA.59.2631>
- Z. Leghtas, G. Kirchmair, B. Vlastakis, R. J. Schoelkopf, M. H. Devoret and M. Mirrahimi, *Hardware-efficient autonomous quantum memory protection*, Phys. Rev. Lett. 111 (2013), 120501. <https://doi.org/10.1103/PhysRevLett.111.120501>
- M. Mirrahimi, Z. Leghtas, V. V. Albert, S. Touzard, R. J. Schoelkopf, L. Jiang and M. H. Devoret, *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. <https://doi.org/10.1088/1367-2630/16/4/045014>
