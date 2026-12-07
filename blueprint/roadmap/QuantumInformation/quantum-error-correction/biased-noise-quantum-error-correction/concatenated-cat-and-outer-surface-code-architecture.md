# Concatenated bosonic cat and outer rectangular surface-code architecture

Concatenating stabilized cat qubits (fixed amplitude $|\alpha|$ with $p_{ZY}(\alpha) < p_{\mathrm{th}, Z}$ and $p_{XY}(\alpha) = O(e^{-2|\alpha|^2})$) with an outer rectangular $d_x \times d_z$ surface code suppresses bit-flip errors as $O(d_z e^{-(d_x + 1)|\alpha|^2})$, eliminating the 1D repetition-cat bit-flip floor.

Consider a two-layer bosonic-topological architecture whose physical qubits are stabilized cat qubits at a fixed amplitude $|\alpha| > 0$ satisfying $p_{ZY}(\alpha) < p_{0, Z}$ and $p_{XY}(\alpha) = c_0 e^{-2|\alpha|^2} < p_{0, X}$ (with noise bias $\eta = p_Z / (p_X + p_Y) \gg 1$), encoded into an outer unrotated rectangular $d_x \times d_z$ planar CSS or $XZZX$ surface code ($d_x \ge 3$ odd, $d_z \ge d_x$).

**(Theorem, Scaling under Leading-Order Minimum-Weight-Chain Model; Chamberland et al. 2022, Sections IV–V).** Assume the outer code operates in the low-error sub-threshold regime governed by the minimum-weight-chain error rates $p_{L, Z} = c_Z d_x (p_{ZY}(\alpha) / p_{0, Z})^{(d_z + 1)/2}$ and $p_{L, X} = c_X d_z (p_{XY}(\alpha) / p_{0, X})^{(d_x + 1)/2}$.

**(1) Elimination of the 1D bit-flip floor.** Unlike the 1D repetition-cat code (where $d_x = 1$ yields logical bit-flip floor $p_{L, X} = O(d_z p_{XY})$), an outer rectangular surface code with $X$-distance $d_x \ge 3$ multiplies the exponential bit-flip suppression exponent by $(d_x + 1)/2$:

$$
p_{L, X}(d_x, d_z, \alpha) = c_X d_z \left(\frac{c_0}{p_{0, X}}\right)^{(d_x + 1)/2} \exp\bigl(-(d_x + 1)|\alpha|^2\bigr),
$$

while suppressing logical phase-flip errors to $p_{L, Z}(d_x, d_z, \alpha) = c_Z d_x (p_{ZY}(\alpha) / p_{0, Z})^{(d_z + 1)/2}$.

**(2) Overhead scaling at fixed cat amplitude.** Holding $|\alpha|$ fixed such that $p_{ZY}(\alpha) < p_{0, Z}$ (note that increasing $|\alpha|^2$ increases $p_{ZY}(\alpha)$ linearly unless $\kappa_1 / \kappa_2$ decreases simultaneously), targeting logical error rate $\varepsilon \to 0^+$ requires

$$
d_x = \frac{2 \ln(1 / \varepsilon)}{2|\alpha|^2 + \ln(p_{0, X} / c_0)}\bigl(1 + o(1)\bigr), \qquad d_z = \frac{2 \ln(1 / \varepsilon)}{\ln(p_{0, Z} / p_{ZY}(\alpha))}\bigl(1 + o(1)\bigr).
$$

Thus the data-qubit count $n = \Theta(d_x d_z)$ shrinks relative to an isotropic $d_z \times d_z$ patch by the rectangular compression factor $\bigl(2|\alpha|^2 + \ln(p_{0, X}/c_0)\bigr) / \ln(p_{0, Z}/p_{ZY}(\alpha))$, allowing small $X$-distances ($d_x \in \{3, 5\}$) even at ultra-low target error rates $\varepsilon \sim 10^{-15}$ for moderate $|\alpha|^2 \in [4, 8]$.

## Proof sketch

Substituting $p_{XY}(\alpha) = c_0 e^{-2|\alpha|^2}$ into the minimum-weight-chain formula $c_X d_z (p_{XY}/p_{0, X})^{(d_x + 1)/2}$ yields the factor $\exp(-(d_x + 1)|\alpha|^2)$ directly. Setting $p_{L, X} = \varepsilon / 2$ and $p_{L, Z} = \varepsilon / 2$ at fixed $|\alpha|$ (so $p_{ZY}(\alpha) < p_{0, Z}$ stays fixed) and taking logarithms as $\varepsilon \to 0^+$ gives the stated expressions for $d_x$, $d_z$, and their product $d_x d_z$.

## Depends on

- [Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias](rectangular-xzzx-surface-code-aspect-ratio-at-finite-bias.md)
- [Aliferis–Preskill asymmetric concatenated threshold under biased noise](aliferis-preskill-biased-noise-concatenated-threshold.md)
- [Bosonic cat codes and photon-number parity](../bosonic-codes/bosonic-cat-codes-and-photon-number-parity.md)

## Proof depends on

- [Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias](rectangular-xzzx-surface-code-aspect-ratio-at-finite-bias.md)
- [Aliferis–Preskill asymmetric concatenated threshold under biased noise](aliferis-preskill-biased-noise-concatenated-threshold.md)

## Sources

- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Sections IV–V. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
- J. Guillaud and M. Mirrahimi, *Error rates and resource overheads of repetition cat qubits*, Phys. Rev. A 103 (2021), 042413, Section V. [https://doi.org/10.1103/PhysRevA.103.042413](https://doi.org/10.1103/PhysRevA.103.042413)
