# Transversal gate

Let `σ` index a finite physical basis and `κ i` the finite basis of
subsystem group `i`, all with decidable equality. Fix a finite group index with decidable equality
and a product-basis labeling `e : σ ≃ (∀ i, κ i)` for the grouping. A complex unitary `U` is
transversal for `e` if its matrix in that product basis is the tensor product of one unitary on
each `κ i`. The factors may differ. For `m` blocks of `n` qubits, `e` transposes the block and
site indices, and each group has basis `Fin m → Fin 2`. Factorization must hold in the given
labeling, not up to a permutation between groups. Code-subspace preservation is a separate
condition. With no groups, the tensor product is the scalar `1`; if a group has an empty basis,
the physical matrix has no entries.

This is the unitary case of Eastin and Knill (2009), p. 110502-1, definition of transversal
operators; for the corresponding sites of qubit blocks, see Gottesman (2010), §4.3.
