# The commutant criterion for correctability

Let Φ(ρ)=Σ_aE_aρE_a* be a finite-dimensional complex CPTP channel and P a projection.
A *-subalgebra A⊂B(PH) is correctable iff [X,PE_a*E_bP]=0 for every X∈A and all a,b. The
statement allows 1_A≠P.

## Proof sketch

Necessity follows from preservation of all observables after recovery. For sufficiency
decompose A into matrix sectors, construct the corresponding subspace/subsystem
correction maps and use the cross-sector Kraus orthogonality to assemble one channel.

## Depends on

- [Correctable operator algebras](correctable-operator-algebra.md)

## Proof depends on

- [The Knill–Laflamme conditions](../knill-laflamme-conditions/is-correctable-iff-knill-laflamme.md)

## Sources

- Cédric Bény, Achim Kempf and David W. Kribs, Quantum error correction of observables, Physical Review A 76 (2007), 042303 — [checked edition](https://arxiv.org/abs/0705.1574), Theorem 9 and its constructive proof, author-copy pp.10–11.
