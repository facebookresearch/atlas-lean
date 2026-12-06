# MA ⊆ QCMA ⊆ QMA

Every decision problem $L$ in $\mathrm{MA}$, read as the promise problem whose yes-instances are the bitstrings $L$ accepts and whose no-instances are those it rejects, is in [QCMA](quantum-classical-merlin-arthur.md); and every promise problem in QCMA is in [QMA](../../local-hamiltonian-problem/qmapromise.md).

## Expansion

The first inclusion simulates Arthur's polynomial-time predicate by a quantum circuit with fair coins; the second has the verifier measure the witness register in the computational basis before running the QCMA verifier.

## Sources

- Pawel Wocjan, Dominik Janzing, Thomas Beth, "Two QCMA-complete problems", *Quantum Information and Computation* 3(6) (2003), Introduction, first paragraph ("contains MA [1], and is contained in QMA [2]"); numbering as in arXiv:quant-ph/0305090v1.
- Dorit Aharonov, Tomer Naveh, "Quantum NP - A Survey", arXiv:quant-ph/0210077 (2002), Claim 1, with its proof, for QCMA of languages (Definition 4).
