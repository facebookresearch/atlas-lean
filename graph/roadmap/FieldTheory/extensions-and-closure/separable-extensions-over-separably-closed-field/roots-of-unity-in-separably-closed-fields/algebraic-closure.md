# Primitive roots of unity in an algebraic closure

Let $F$ be a field and $\overline F$ its algebraic closure. If $n\in\mathbb N$ satisfies $n\cdot1_F\ne0$, then $\overline F^\times$ contains an element of exact order $n$ and the subgroup

$$\mu_n(\overline F)=\{u\in\overline F^\times:u^n=1\}$$

is cyclic. The primitivity assertion is in $\overline F$, not necessarily in $F$. Passing to an algebraic closure does not remove the stated restriction on $n$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 5.8(a) and its proof, pp. 64–65, for the existence of a primitive root and cyclicity in the splitting field of $T^n-1$ when the characteristic does not divide $n$. The pinned result places the root in the algebraic closure.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AlgebraicClosure.hasEnoughRootsOfUnity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/AlgebraicallyClosed.lean#L46 "AlgebraicClosure.hasEnoughRootsOfUnity").
