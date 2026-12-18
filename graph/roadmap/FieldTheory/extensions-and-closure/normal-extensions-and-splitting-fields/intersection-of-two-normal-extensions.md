# The intersection of two normal intermediate fields is normal

Let $M/F$ be an algebraic field extension, with intermediate fields $E_1$ and $E_2$. If $E_1/F$ and $E_2/F$ are normal, so is $(E_1\cap E_2)/F$. Here normality means that the extension is algebraic and the minimal polynomial of each of its elements over the base splits in the extension.

## Remarks

The pinned binary intersection result requires normality of both intermediate fields over the base, but not algebraicity of the ambient field over the base.

## Sources

- The Stacks Project, *Fields*, [Lemma 9.15.3, applied to two intermediate fields](https://stacks.math.columbia.edu/tag/09HP), revision 58aa52616ac4dd2abbe09658e4f090f126371076.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), Chapter 3, Definition 3.7, p. 37, for normality.
- Pinned Mathlib: [IntermediateField.normal_inf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Normal/Basic.lean#L155 "IntermediateField.normal_inf").
