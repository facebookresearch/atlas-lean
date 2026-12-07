# Random-bond Ashkin–Teller statistical-mechanics mapping for biased surface codes

Under biased Pauli noise $(p_X, p_Y, p_Z)$, logical coset probabilities of Clifford-deformed surface codes map exactly onto partition functions of a 2D random-bond Ashkin–Teller (eight-vertex) model along the generalized Nishimori sheet, reducing to decoupled 1D random-bond Ising chains as $J_Z \to +\infty$ at infinite bias.

Let $\mathcal{C}$ be a 2D surface code (CSS, $XY$, or $XZZX$) on $n$ physical qubits under i.i.d. single-qubit biased Pauli noise $(p_I, p_X, p_Y, p_Z)$ with $p_I = 1 - p_X - p_Y - p_Z > 0$ and $p_X, p_Y, p_Z > 0$.

**(Theorem, Tuckett et al. 2019; Bonilla Ataides et al. 2021; Dua et al. 2024).**

**(1) Exact coset partition-function identity.** For any Pauli error $E$ with stabilizer coset $[E] = E \cdot \mathcal{S}$, parameterizing each stabilizer element $g \in \mathcal{S}$ by binary Ising spins $s_p \in \{-1, +1\}$ on the check generators yields the exact identity

$$
\Pr\bigl([E]\bigr) = \frac{C(p_I, p_X, p_Y, p_Z)^n}{|\ker(\mathbf{s} \mapsto g(\mathbf{s}))|} \sum_{\mathbf{s}} \exp\bigl(-\beta H_E(\mathbf{s})\bigr), \qquad C = (p_I p_X p_Y p_Z)^{1/4},
$$

where the effective classical spin Hamiltonian on the check lattice is the *random-bond Ashkin–Teller (eight-vertex) model*

$$
-\beta H_E(\mathbf{s}) = \sum_{e} \Bigl(J_X \xi_e^X \sigma_e^{(1)} + J_Z \xi_e^Z \sigma_e^{(2)} + J_Y \xi_e^X \xi_e^Z \sigma_e^{(1)} \sigma_e^{(2)}\Bigr)
$$

with disorder signs $\xi_e^X, \xi_e^Z \in \{-1, +1\}$ determined by $E$, spin products $\sigma_e^{(1)}, \sigma_e^{(2)}$ encoding whether $g(\mathbf{s})$ commutes or anticommutes with $X_e$ and $Z_e$ respectively (so in the $XZZX$ code, $\sigma_e^{(1)}$ is the pair of $Z$-type checks meeting $e$ along the $X$-axis and $\sigma_e^{(2)}$ is the pair of $X$-type checks meeting $e$ along the $Z$-axis), and couplings fixed by the *generalized Nishimori conditions*

$$
J_X = \frac{1}{4}\ln\!\left(\frac{p_I p_X}{p_Y p_Z}\right), \qquad J_Y = \frac{1}{4}\ln\!\left(\frac{p_I p_Y}{p_X p_Z}\right), \qquad J_Z = \frac{1}{4}\ln\!\left(\frac{p_I p_Z}{p_X p_Y}\right).
$$

**(2) Degenerate limits.**

- Under uncorrelated $X$/$Z$ noise ($p_I p_Y = p_X p_Z$), $J_Y = 0$ and the Ashkin–Teller model decouples into two independent 2D random-bond Ising models with couplings $J_X, J_Z$.
- In the pure-$Z$ limit ($p_X, p_Y \to 0^+$ with $p_Z = p \in (0, 1/2)$ and $p_I = 1 - p$) of the $XZZX$ code, the coupling $J_Z = \frac{1}{4}\ln\frac{(1 - p)p}{p_X p_Y} \to +\infty$ locks $\sigma_e^{(2)} = \xi_e^Z$ identically (enforcing that $g(\mathbf{s})$ is pure-$Z$ on the error support), while the remaining finite coupling $J_X + J_Y = \frac{1}{4}\ln\frac{p_I^2}{p_Z^2} = \frac{1}{2}\ln\frac{1 - p}{p}$ governs decoupled 1D random-bond Ising chains along the pure-$Z$ lines whose exact disorder critical point is $p_c = 1/2$.
- For the odd-$d$ rotated planar $XY$ code under pure $Z$-noise, no nontrivial pure-$Z$ stabilizer exists, so the locked partition function collapses to a single term per coset and exact decoding reduces to a weight comparison against $\prod_e Z_e$.

## Proof sketch

Write the single-qubit error probability for $E'_e \in \{I, X, Y, Z\}$ as $\Pr(E'_e) = C \exp(J_X \tau_X + J_Y \tau_Y + J_Z \tau_Z)$ where $(\tau_X, \tau_Y, \tau_Z) \in \{(+1,+1,+1), (+1,-1,-1), (-1,+1,-1), (-1,-1,+1)\}$ encodes the Pauli type via characters of $\mathbb{Z}_2 \times \mathbb{Z}_2$ ($\tau_Y = \tau_X \tau_Z$). Taking logarithms of the four probabilities and inverting the $4 \times 4$ Walsh–Hadamard matrix uniquely solves for $C = (p_I p_X p_Y p_Z)^{1/4}$ and $(J_X, J_Y, J_Z)$. Multiplying over all $n$ qubits yields the prefactor $C^n$, and summing over all spin configurations $\mathbf{s}$ (dividing by the redundancy $|\ker(\mathbf{s} \mapsto g(\mathbf{s}))|$) gives the exact Ashkin–Teller partition function. As $p_X, p_Y \to 0^+$, $J_Z \to +\infty$ freezes $\xi_e^Z \sigma_e^{(2)} = +1$, leaving $(J_X + J_Y)\xi_e^X \sigma_e^{(1)} = \frac{1}{2}\ln((1 - p)/p)\, \xi_e^X \sigma_e^{(1)}$ on the residual 1D Ising chains.

## Depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [$XY$ surface code and ultrahigh biased-noise threshold](xy-surface-code-and-biased-noise-threshold.md)
- [Toric code maximum-likelihood decoding and Nishimori statistical-mechanics mapping](../decoding-and-thresholds-for-surface-and-ldpc-codes/toric-code-maximum-likelihood-decoding-and-nishimori-mapping.md)

## Proof depends on

- [Toric code maximum-likelihood decoding and Nishimori statistical-mechanics mapping](../decoding-and-thresholds-for-surface-and-ldpc-codes/toric-code-maximum-likelihood-decoding-and-nishimori-mapping.md)
- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- D. K. Tuckett, A. S. Darmawan, C. T. Chubb, S. Bravyi, S. D. Bartlett and S. T. Flammia, *Tailoring Surface Codes for Highly Biased Noise*, Phys. Rev. X 9 (2019), 041031, Section III. [https://doi.org/10.1103/PhysRevX.9.041031](https://doi.org/10.1103/PhysRevX.9.041031)
- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
- A. Dua, A. Kubica, L. Jiang, S. T. Flammia and M. J. Gullans, *Clifford-Deformed Surface Codes*, PRX Quantum 5 (2024), 010347, Section III. [https://doi.org/10.1103/PRXQuantum.5.010347](https://doi.org/10.1103/PRXQuantum.5.010347)
