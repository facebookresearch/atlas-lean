# The normal closure of a finite separable extension is Galois

Let $E/F$ be a finite separable extension, and let $N$ be its normal closure in an algebraic closure of $F$. Then $N/F$ is Galois: it is normal and separable.

## Remarks

In a tower $F\subseteq E\subseteq L$ with $E/F$ separable and $L/F$ normal, the credited instance gives normality and separability for the field generated in $L$ by the images of the $F$-embeddings of $E$. The instance does not assume finite degree. For finiteness in the textbook setting, see [A finite field extension has a finite normal closure](existence-of-a-finite-normal-closure.md).

## Sources

- The Stacks Project, *Fields*, [Lemma 9.21.5](https://stacks.math.columbia.edu/tag/0EXM), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- The Stacks Project, *Fields*, [Lemma 9.16.3](https://stacks.math.columbia.edu/tag/09DT), revision 58aa52616ac4dd2abbe09658e4f090f126371076, for finiteness of the normal closure.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 3, Definition 3.9, p. 37, for the finite Galois convention.
- Pinned Mathlib: [IsGalois.normalClosure_of_isSeparable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Basic.lean#L607 "IsGalois.normalClosure_of_isSeparable").
- Pinned Mathlib, separate finiteness result: [normalClosure.is_finiteDimensional](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Normal/Closure.lean#L173 "normalClosure.is_finiteDimensional").
