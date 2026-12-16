# Canonical upper truncation of a cochain complex — definition

In a category with zero morphisms and a zero object, let $K$ be an integer-indexed cochain complex admitting homology in every degree. Its canonical truncation at or below an integer $n$ keeps $K^i$ below $n$, uses the kernel of the outgoing differential (the cycles) in degree $n$, and is zero above $n$. The incoming differential at $n$ factors through the cycles inclusion.

Source: Mathlib, [`CochainComplex.truncLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Embedding/CochainComplex.lean#L41 "CochainComplex.truncLE").
