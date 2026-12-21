# The extension degree given by a reduced rational function

Let $K$ be a field, $t$ an indeterminate, and $u=P(t)/Q(t)\in K(t)$ a reduced
fraction with monic denominator. Write $d(H)$ for the usual degree of a nonzero
polynomial and set $d(0)=0$. With natural-number rank (finite dimension, or zero for
an infinite-dimensional space), one has

$$
\operatorname{finrank}_{K(u)}K(t)=\max\{d(P),d(Q)\}.
$$

For nonconstant $u$, this is the finite field degree $[K(t):K(u)]$. For a constant
$u$, including $u=0$, the extension is $K(t)/K$, of infinite dimension, and both
sides of the natural-number formula are zero.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Lemma 9.24, p. 118, for the finite extension defined by a nonconstant rational function; no zero-valued rank convention is used there.
- George M. Bergman, [*Lüroth’s Theorem, and some related results, developed as a series of exercises*](https://math.berkeley.edu/~gbergman/grad.hndts/Luroth.pdf), Math 250A, exercise (11), p. 2, asks for the degree formula for nonconstant $u$ in reduced form.
- Pinned formal statement: [RatFunc.finrank_eq_max_natDegree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/IntermediateField.lean#L165 "RatFunc.finrank_eq_max_natDegree").
