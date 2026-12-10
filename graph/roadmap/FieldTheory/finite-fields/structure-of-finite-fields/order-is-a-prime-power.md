# The order of a finite field is a prime power

Let $F$ be a [field](../../../Algebra/rings-and-fields/field.md) with finitely many elements. Then the number $|F|$ of its elements is a prime power: there are a prime $p$ and an integer $n \ge 1$ with $|F| = p^n$.

## Remarks

Conversely, every prime power is the number of elements of some field: [The Galois field with pⁿ elements](../finite-field-existence.md).

## Sources

- Keith Conrad, *Finite fields*, expository notes, https://kconrad.math.uconn.edu/blurbs/galoistheory/finitefields.pdf (copy dated 21 September 2025), Theorem 1.5, p. 1.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`FiniteField.isPrimePow_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Finite/Basic.lean#L270 "FiniteField.isPrimePow_card"), in `Mathlib.FieldTheory.Finite.Basic`.
