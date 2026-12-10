# Embeddings of a simple algebraic extension correspond to roots

Let $E/F$ and $L/F$ be field extensions, and let $\alpha\in E$ be algebraic over $F$ with minimal polynomial $m\in F[X]$. Evaluation at $\alpha$ gives a bijection from the $F$-embeddings $F(\alpha)\to L$ to the set of roots of $m$ in $L$. Thus each distinct root supplies one embedding, regardless of its multiplicity.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 2, Proposition 2.1(b), p. 27.
- Pinned Mathlib: [IntermediateField.algHomAdjoinIntegralEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean#L649 "IntermediateField.algHomAdjoinIntegralEquiv").
