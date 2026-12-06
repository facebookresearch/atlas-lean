# Finite-squeezing approximate GKP codes and asymptotic shift-error scaling

Regularizing the ideal GKP Dirac combs by the Fock-space envelope $e^{-\Delta^2 \hat{n}}$ ($\Delta > 0$) produces normalizable finite-energy codewords $|\tilde{0}_\Delta\rangle, |\tilde{1}_\Delta\rangle \in L^2(\mathbb{R})$ with mean photon number $\bar{n} \sim \frac{1}{2\Delta^2} - \frac{1}{2}$ and logical shift-decoding error decaying asymptotically as $\frac{2\Delta}{\pi} e^{-\pi / (4\Delta^2)}$ as $\Delta \to 0$.

Let $\Delta > 0$ be the finite-squeezing parameter, let $\hat{n} = \hat{a}^\dagger \hat{a}$ be the bosonic number operator, and let $|0_{\mathrm{GKP}}\rangle, |1_{\mathrm{GKP}}\rangle$ be the ideal square-lattice qubit ($n = 2, \alpha = \sqrt{\pi}$) GKP Dirac combs supported on $\sqrt{\pi}(2\mathbb{Z})$ and $\sqrt{\pi}(2\mathbb{Z} + 1)$ respectively.

(Gottesman–Kitaev–Preskill 2001, Section V)

**(1) Normalizable envelope codewords and mean photon number.** Defining the Fock-damped finite-energy codewords

$$
|\tilde{\mu}_\Delta\rangle = \frac{1}{\mathcal{N}_\mu(\Delta)}\, e^{-\Delta^2 \hat{n}}\, |\mu_{\mathrm{GKP}}\rangle \in L^2(\mathbb{R}), \qquad \mu \in \{0, 1\},
$$

each $|\tilde{\mu}_\Delta\rangle$ is normalizable ($\mathcal{N}_\mu(\Delta) < \infty$) and its position wavefunction is a Gaussian-enveloped sum of squeezed Gaussians of width $\Delta$ centered at $\sqrt{\pi}(2s + \mu)$. As $\Delta \to 0^+$, the mean photon number scales as $\bar{n} = \langle \tilde{\mu}_\Delta | \hat{n} | \tilde{\mu}_\Delta \rangle = \frac{1}{2\Delta^2} - \frac{1}{2} + \frac{\Delta^2}{6} + O(\Delta^4)$, while the codeword overlap satisfies $|\langle \tilde{0}_\Delta | \tilde{1}_\Delta \rangle| = O(e^{-\pi/(4\Delta^2)})$.

**(2) Asymptotic logical error rate in the small-$\Delta$ limit.** Under ideal modular quadrature measurement (rounding $q$ to the nearest integer multiple of $\sqrt{\pi}$), the probability that a single Gaussian peak of width $\Delta$ spills outside the decision interval $(-\sqrt{\pi}/2, \sqrt{\pi}/2)$ is $\operatorname{erfc}\bigl(\frac{\sqrt{\pi}}{2\Delta}\bigr)$, yielding the leading small-$\Delta$ logical-error asymptotic

$$
p_{\mathrm{err}}(\Delta) \sim \frac{2\Delta}{\pi}\, \exp\!\left(-\frac{\pi}{4\Delta^2}\right) \qquad (\Delta \to 0^+),
$$

which vanishes super-polynomially in the mean photon number $\bar{n} \approx \frac{1}{2\Delta^2}$ as $O(\bar{n}^{-1/2} e^{-\pi \bar{n} / 2})$.

## Proof sketch

Applying $e^{-\Delta^2 \hat{n}}$ in the position representation uses the Mehler kernel to map each Dirac delta $|q_0\rangle$ to a Gaussian centered at $q_0 \operatorname{sech}(\Delta^2)$ with variance $\frac{1}{2}\tanh(\Delta^2) \sim \frac{\Delta^2}{2}$ damped by $\exp(-\frac{1}{2}\tanh(\Delta^2) q_0^2)$, giving $\bar{n} = \frac{1}{2}\langle \hat{q}^2 + \hat{p}^2 - 1 \rangle \sim \frac{1}{2\Delta^2} - \frac{1}{2}$. In the $\Delta \to 0^+$ regime, neighboring peaks have exponentially smaller overlap $O(e^{-\pi/(2\Delta^2)})$, so the probability of falling into the wrong Voronoi interval around $\sqrt{\pi}(2s + 1)$ is dominated by the single-Gaussian tail $\frac{2}{\sqrt{\pi}}\int_{\sqrt{\pi}/(2\Delta)}^\infty e^{-x^2}\,dx = \operatorname{erfc}\bigl(\frac{\sqrt{\pi}}{2\Delta}\bigr) \sim \frac{2\Delta}{\pi} e^{-\pi/(4\Delta^2)}$.

## Depends on

- [Gottesman–Kitaev–Preskill code](gottesman-kitaev-preskill-code.md)
- [GKP stabilizer commutation and logical Pauli algebra](gkp-stabilizer-commutation-and-logical-paulis.md)
- [Weyl displacement operators and phase-space commutation relations](weyl-displacement-operators-and-phase-space-commutation.md)

## Proof depends on

- [GKP stabilizer commutation and logical Pauli algebra](gkp-stabilizer-commutation-and-logical-paulis.md)

## Sources

- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*, Phys. Rev. A 64 (2001), 012310, Section V. <https://doi.org/10.1103/PhysRevA.64.012310>
