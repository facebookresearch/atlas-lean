# Normalized traces compose in algebraic towers

For a tower $F\subseteq E\subseteq K$ of algebraic field extensions of characteristic zero, normalized traces satisfy

$$\tau_{E/F}\circ\tau_{K/E}=\tau_{K/F}.$$

This is an identity of $F$-linear maps $K\to F$: the $E$-linear map $\tau_{K/E}$ is viewed as $F$-linear by restriction of scalars. Neither step of the tower has to have finite degree.

## Related results

- [Normalized and ordinary traces in a finite extension](trace-divided-by-the-degree.md)
- [Normalized trace is unchanged by an embedding over the base field](compatibility-with-embeddings.md)
- [Composition of traces in a tower of finite free commutative algebras](https://github.com/facebookresearch/atlas-lean/blob/da074641828462a2cf90a1c2109a50bbebe4dfac/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/trace-in-a-tower.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 5, Proposition 5.48, p. 84, for composition of **ordinary** traces in finite field towers. The normalized composition without finite-degree assumptions is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.normalizedTrace_trans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/NormalizedTrace.lean#L221 "Algebra.normalizedTrace_trans").
