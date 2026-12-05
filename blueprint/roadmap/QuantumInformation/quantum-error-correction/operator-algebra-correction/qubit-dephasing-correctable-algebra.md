# Correctable observables for qubit dephasing

For the qubit channel Φ(ρ)=(ρ+ZρZ)/2 with Z=diag(1,−1) and P=1, the maximal correctable
algebra is the diagonal algebra {Z}′. The diagonal observables are already conserved by Φ;
the full matrix algebra is not correctable.

## Proof sketch

The Kraus products span I and Z. Their commutant is the diagonal algebra, so the
maximal-algebra criterion gives the claim. Directly Φ* fixes every diagonal matrix.

## Depends on

- [The maximal correctable algebra](maximal-correctable-algebra.md)

## Proof depends on

- [The commutant criterion for correctability](commutant-correctability-criterion.md)

## Sources

- Cédric Bény, Achim Kempf and David W. Kribs, Quantum error correction of observables, Physical Review A 76 (2007), 042303 — [checked edition](https://arxiv.org/abs/0705.1574), Theorem 9/Corollary 10; the displayed Pauli dephasing calculation is an elementary source-identification example.
