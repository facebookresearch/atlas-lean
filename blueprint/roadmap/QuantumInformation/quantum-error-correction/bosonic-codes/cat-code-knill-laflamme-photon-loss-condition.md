# Knill–Laflamme photon-loss condition for four-component cat codes

For the four-component bosonic cat code of amplitude $\alpha > 0$, the Knill–Laflamme conditions for the single-photon-loss error set $\{I, a\}$ reduce to the equality of the codewords' mean photon numbers, which suitable amplitudes $\alpha$ achieve.

Let $|0_L\rangle, |1_L\rangle$ be the four-component cat codewords of amplitude $\alpha > 0$ (supported on Fock states $n \equiv 0 \pmod 4$ and $n \equiv 2 \pmod 4$, respectively), and consider the single-photon-loss error set $\mathcal{E} = \{I, a\}$ (the leading Kraus operators of amplitude damping).

**(1)** (Exact off-diagonal and parity-orthogonality conditions) For every $\alpha > 0$:
   - $\langle 0_L | a | 0_L \rangle = \langle 1_L | a | 1_L \rangle = \langle 0_L | a | 1_L \rangle = \langle 1_L | a | 0_L \rangle = 0$ (since $a$ maps even Fock states to odd Fock states);
   - $\langle 0_L | a^\dagger a | 1_L \rangle = 0$ (since $a^\dagger a$ preserves $n \bmod 4$).

**(2)** (Diagonal photon-number condition) The mean photon numbers in $|0_L\rangle$ and $|1_L\rangle$ are

$$
\langle 0_L | a^\dagger a | 0_L \rangle = \alpha^2\,\frac{\sinh(\alpha^2) - \sin(\alpha^2)}{\cosh(\alpha^2) + \cos(\alpha^2)}, \qquad \langle 1_L | a^\dagger a | 1_L \rangle = \alpha^2\,\frac{\sinh(\alpha^2) + \sin(\alpha^2)}{\cosh(\alpha^2) - \cos(\alpha^2)}.
$$

Consequently, the remaining Knill–Laflamme condition is $\langle 0_L | a^\dagger a | 0_L \rangle = \langle 1_L | a^\dagger a | 1_L \rangle$, and suitable amplitudes $\alpha$ equalize the two mean photon numbers (Li et al., who give $\langle C^n | \hat{n} | C^n \rangle = \alpha^2 N_{n-1}/N_n$, of which the display above is the $d = 2$ instance).

## Expansion

Derived here, not stated in a cited source: the exact Knill–Laflamme condition $\langle 0_L | a^\dagger a | 0_L \rangle = \langle 1_L | a^\dagger a | 1_L \rangle$ holds if and only if

$$
\tan(\alpha^2) = -\tanh(\alpha^2),
$$

which has infinitely many positive solutions (the smallest being $\alpha^2 \approx 2.36502$, $\alpha \approx 1.53786$). Away from these sweet spots, $|\langle 0_L | \hat{n} | 0_L \rangle - \langle 1_L | \hat{n} | 1_L \rangle| = O(\alpha^2 e^{-\alpha^2})$ vanishes exponentially in $\alpha^2$.

## Proof sketch

Write the unnormalized Fock projections $P_k|\alpha\rangle = \sum_{m=0}^{\infty} \frac{\alpha^{4m+k}}{\sqrt{(4m+k)!}}|4m+k\rangle$ for $k \in \{0, 1, 2, 3\}$ with squared norms $N_0(\alpha^2) = \frac{1}{2}(\cosh \alpha^2 + \cos \alpha^2)$, $N_1(\alpha^2) = \frac{1}{2}(\sinh \alpha^2 + \sin \alpha^2)$, $N_2(\alpha^2) = \frac{1}{2}(\cosh \alpha^2 - \cos \alpha^2)$, and $N_3(\alpha^2) = \frac{1}{2}(\sinh \alpha^2 - \sin \alpha^2)$ (times $e^{-\alpha^2}$). Since $a|0_L\rangle$ has squared norm $\alpha^2 N_3 / N_0$ and $a|1_L\rangle$ has squared norm $\alpha^2 N_1 / N_2$, equality $N_3 / N_0 = N_1 / N_2$ expands to $(\sinh \alpha^2 - \sin \alpha^2)(\cosh \alpha^2 - \cos \alpha^2) = (\sinh \alpha^2 + \sin \alpha^2)(\cosh \alpha^2 + \cos \alpha^2)$, which simplifies to $\sinh(\alpha^2)\cos(\alpha^2) + \cosh(\alpha^2)\sin(\alpha^2) = 0$, i.e. $\tan(\alpha^2) = -\tanh(\alpha^2)$.

## Depends on

- [Bosonic cat codes and photon-number parity](bosonic-cat-codes-and-photon-number-parity.md)
- [The Knill–Laflamme conditions](../knill-laflamme-conditions/is-correctable-iff-knill-laflamme.md)

## Proof depends on

- [Bosonic cat codes and photon-number parity](bosonic-cat-codes-and-photon-number-parity.md)

## Sources

- M. Mirrahimi, Z. Leghtas, V. V. Albert, S. Touzard, R. J. Schoelkopf, L. Jiang and M. H. Devoret, *Dynamically protected cat-qubits: a new paradigm for universal quantum computation*, New J. Phys. 16 (2014), 045014, Section 2. <https://doi.org/10.1088/1367-2630/16/4/045014>
- L. Li, C.-L. Zou, V. V. Albert, S. Muralidharan, S. M. Girvin and L. Jiang, *Cat codes with optimal decoherence suppression for a lossy bosonic channel*, Phys. Rev. Lett. 119 (2017), 030502, equations (3)–(5). <https://doi.org/10.1103/PhysRevLett.119.030502>
