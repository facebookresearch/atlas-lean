# No-broadcasting for a pair of mixed states

Two density matrices ρ₀ and ρ₁ on a finite-dimensional complex Hilbert space can be
broadcast by one CPTP map if and only if [ρ₀,ρ₁] = 0. Broadcasting means that both
output marginals equal ρ_s on input ρ_s, for s = 0,1.

## Proof sketch

Broadcasting and fidelity monotonicity force both marginal measurement constructions to
attain the original root fidelity. Use the optimal-POVM equality conditions from the
polar decomposition: the two output relations give the same positive likelihood operator
M, and the unitary spectral relation forces output support only where the two M
eigenvalues agree. Partial trace then gives [M,ρ₀] = 0, and ρ₀ = Mρ₁M implies [ρ₀,ρ₁] =
0. For singular states, restrict to their joint support and replace the pair by positive
mixtures with its average; linearity preserves broadcasting and the commutator is
multiplied by a nonzero scalar. For commuting states, copying their common eigenbasis
broadcasts the pair.

## Depends on

- [Quantum channel](../../../quantum-operations/quantum-channel.md)
- [Density matrices, pure states and reduced states](../../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Proof depends on

- [Monotonicity of fidelity under channels](../../../quantum-operations/monotonicity-of-fidelity-under-channels.md)
- [Extremal values and multiplicativity of fidelity](../../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/fidelity-extremal-values-and-multiplicativity.md)
- [Fidelity and optimal POVMs](../../../quantum-operations/povms-and-measurement-readout/fidelity-optimal-povm-characterization.md)

## Sources

- Howard Barnum, Carlton Caves, Christopher Fuchs, Richard Jozsa and Benjamin Schumacher, Noncommuting mixed states cannot be broadcast, Physical Review Letters 76 (1996), 2818–2821 — [checked edition](https://arxiv.org/abs/quant-ph/9511010), Equations (5)–(11) optimal-POVM characterization and (17)–(31) broadcasting proof, author-copy pp.4–10; singular-state reduction derived using channel linearity.
