# Algebraically closed field

A field $F$ is *algebraically closed* when every nonconstant $f\in F[X]$ factors completely over $F$. More explicitly, for $n=\deg f>0$ one can write

$$
f(X)=a\prod_{j=1}^{n}(X-r_j)
$$

with $a\in F^\times$ and $r_1,\ldots,r_n\in F$. The roots in this expression need not be distinct.

## Remarks

Mathlib asks that every polynomial split, including constants. Constants, including zero, already satisfy its splitting convention.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, Proposition 1.43(a) and Definition 1.44(a), p. 25.
- Pinned Mathlib: [IsAlgClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L62 "IsAlgClosed").
