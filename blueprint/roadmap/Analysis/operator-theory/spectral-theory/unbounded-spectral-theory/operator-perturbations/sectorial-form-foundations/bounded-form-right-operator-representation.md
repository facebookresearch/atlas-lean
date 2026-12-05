# Right-operator representation of a bounded sesquilinear form

For a complex Hilbert space V and a bounded conjugate-first sesquilinear form b on V, there is a unique bounded linear B:V→V with b[u,v]=⟨u,Bv⟩. If M≥0 and |b[u,v]|≤M||u||||v||, then ||B||≤M.

## Proof sketch

The Riesz representation theorem for bounded sesquilinear forms gives C with ⟨Cu,v⟩=b[u,v]. Take B=C*. The adjoint identity gives the desired orientation and preserves its norm. Uniqueness follows because inner products separate points; the bound follows by taking the supremum over unit u.

## Depends on

- [Real and complex Hilbert spaces](../../../../../hilbert-spaces/hilbert-space.md)

## Proof depends on

- [Riesz representation theorem for Hilbert spaces](../../../../../hilbert-spaces/riesz-representation-hilbert.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../bounded-operators/hilbert-adjoint-operator.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), VI §2.1 bounded-form representation and (2.3), printed pp. 322–323.
- Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Dual.lean), InnerProductSpace.continuousLinearMapOfBilin and its application/uniqueness identities, lines 189–219; complete RCLike Hilbert standing variables.
