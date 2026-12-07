# Circuit-level biased-noise qLDPC and concatenated bosonic fault-tolerance thresholds

Establishing rigorous circuit-level fault-tolerance thresholds and constant-overhead space-time scaling for bias-tailored quantum LDPC and concatenated bosonic architectures with bias-preserving syndrome extraction remains a central frontier problem.

Consider a family of constant-rate bias-tailored quantum LDPC codes (such as Clifford-deformed hypergraph-product or lifted-product codes) implemented on physical qubits with strongly $Z$-biased circuit-level noise ($\eta = p_Z / (p_X + p_Y) \gg 1$) using bias-preserving two-qubit gates and fault-tolerant syndrome extraction.

**(Frontier Target Statement).** The target theorem seeks to establish that under a circuit-level biased local stochastic noise model where non-$Z$ faults remain below the circuit bit-flip floor while $Z$-faults lie below a bias-enhanced circuit-level threshold $p_{\mathrm{th}, Z}^{\mathrm{LDPC}}(\eta) > p_{\mathrm{th}}^{\mathrm{iso}}$, suitable families of constant-rate bias-tailored qLDPC codes equipped with efficient decoding (such as biased BP+OSD or single-shot expander decoders) achieve fault-tolerant quantum memory and universal computation with constant asymptotic qubit overhead $O(1)$ per logical qubit and strictly higher dephasing thresholds than un-tailored CSS qLDPC codes (motivated by Roffe et al. 2023 for bias-tailored qLDPC codes and Chamberland et al. 2022 for concatenated bosonic cat architectures).

## Expansion

This is an umbrella frontier node. A complete expansion adds self-contained pages for:

- **Bias-preserving syndrome-extraction schedules for non-CSS Clifford-deformed qLDPC codes:** Construction of bounded-depth CNOT/CZ schedules on bias-tailored lifted-product codes that avoid converting ancilla $Z$-errors into data $X$-errors and bound hook-error distance degradation.
- **Biased BP+OSD and single-shot decoding guarantees under circuit-level noise:** Rigorous sub-threshold logical error bounds for belief propagation with ordered-statistics decoding (or small-set-flip decoding) initialized with biased log-likelihood ratios under measurement and gate faults (Roffe et al. 2023, Section 5).
- **Fault-tolerant logical gate teleportation and lattice surgery in bias-tailored LDPC blocks:** Space-time overhead analysis for universal logical gates (including bias-preserving Toffoli or lattice-surgery Pauli measurements) on concatenated cat-LDPC architectures.

## Depends on

- [Concatenated bosonic cat and outer rectangular surface-code architecture](concatenated-cat-and-outer-surface-code-architecture.md)
- [Pure-dephasing syndrome decoupling and distance lower bound in bias-tailored qLDPC codes](pure-dephasing-distance-enhancement-in-bias-tailored-qldpc-codes.md)
- [Constant-overhead fault-tolerant quantum computation with quantum LDPC codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/constant-overhead-fault-tolerant-quantum-computation.md)

## Proof depends on

- [Concatenated bosonic cat and outer rectangular surface-code architecture](concatenated-cat-and-outer-surface-code-architecture.md)
- [Pure-dephasing syndrome decoupling and distance lower bound in bias-tailored qLDPC codes](pure-dephasing-distance-enhancement-in-bias-tailored-qldpc-codes.md)
- [Constant-overhead fault-tolerant quantum computation with quantum LDPC codes](../decoding-and-thresholds-for-surface-and-ldpc-codes/constant-overhead-fault-tolerant-quantum-computation.md)

## Sources

- J. Roffe, L. Z. Cohen, A. O. Quintavalle, D. Chandra and E. T. Campbell, *Bias-tailored quantum LDPC codes*, Quantum 7 (2023), 1005, Sections 4–5. [https://doi.org/10.22331/q-2023-05-15-1005](https://doi.org/10.22331/q-2023-05-15-1005)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section V. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
