# Primitive roots of unity in a separable closure

Let $F$ be any field and $F^{\mathrm{sep}}$ its separable closure. For a natural number $n$ such that $n\cdot1_F\ne0$, the field $F^{\mathrm{sep}}$ contains an element of multiplicative order exactly $n$. Moreover,

$$\mu_n(F^{\mathrm{sep}})=\{u\in(F^{\mathrm{sep}})^\times:u^n=1\}$$

is cyclic. No assumption that the base field $F$ already contains a primitive root, or is itself separably closed, is made.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 5.8(a) and its proof, pp. 64–65, for the existence of a primitive root and cyclicity in the splitting field of $T^n-1$ when the characteristic does not divide $n$. The statement here concerns the separable closure of an arbitrary base field.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SeparableClosure.hasEnoughRootsOfUnity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/AlgebraicallyClosed.lean#L60 "SeparableClosure.hasEnoughRootsOfUnity").
