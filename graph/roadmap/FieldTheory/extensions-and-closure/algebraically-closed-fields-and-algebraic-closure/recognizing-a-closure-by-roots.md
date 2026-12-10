# Recognizing an algebraic closure by finding one root

Let $L$ be an algebraic field extension of $F$. Suppose that for every nonconstant $f\in F[X]$ there is some $a\in L$ with $f(a)=0$. Then $L$ is algebraically closed, and hence an algebraic closure of $F$. The root hypothesis tests polynomials over $F$, not over $L$.

## Remarks

Mathlib requires a root only for each monic irreducible polynomial over the base; it still assumes the given field extension is algebraic.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 6, Proposition 6.5, pp. 88–89.
- K. Conrad, [*Constructing Algebraic Closures*](https://kconrad.math.uconn.edu/blurbs/galoistheory/algclosure.pdf), PDF of 31 March 2023, Theorem 2, pp. 1–3.
- Pinned Mathlib: [IsAlgClosure.of_exists_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L113 "IsAlgClosure.of_exists_root").
