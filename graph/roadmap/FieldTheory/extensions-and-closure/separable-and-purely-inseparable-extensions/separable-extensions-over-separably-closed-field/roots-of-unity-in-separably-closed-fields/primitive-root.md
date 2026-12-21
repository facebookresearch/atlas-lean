# Primitive roots of unity in a separably closed field

Let $F$ be a separably closed field, meaning that every separable polynomial over $F$ splits there. Suppose $n$ is a natural number with $n\cdot1_F\ne0$. Then some $\zeta\in F^\times$ has multiplicative order exactly $n$, and the group

$$\mu_n(F)=\{u\in F^\times : u^n=1\}$$

is cyclic. A primitive root has exact order: merely satisfying $u^n=1$ does not specify the order of $u$. In characteristic zero the hypothesis allows every positive $n$; in characteristic $p>0$ it requires $p\nmid n$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Proposition 5.8(a) and its proof, pp. 64–65, for the existence of a primitive root and cyclicity in the splitting field of $T^n-1$ when the characteristic does not divide $n$. The pinned result takes the field itself to be separably closed.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSepClosed.hasEnoughRootsOfUnity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/AlgebraicallyClosed.lean#L29 "IsSepClosed.hasEnoughRootsOfUnity").
