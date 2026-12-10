# A polynomial relation for the indeterminate over a rational subfield

Let $K$ be a field, $t$ an indeterminate, and $u\in K(t)$. Write
$u=P(t)/Q(t)$ in reduced form with $Q$ monic. In the separate indeterminate $T$,
form the polynomial

$$
H_u(T)=P(T)-uQ(T)\in K(u)[T].
$$

Evaluating $H_u$ at $t$ in $K(t)$ gives zero. This holds for all $u$, including a
constant $c$, whose reduced form is $c/1$ and whose relation polynomial is zero.

## Sources

- George M. Bergman, [*Lüroth’s Theorem, and some related results, developed as a series of exercises*](https://math.berkeley.edu/~gbergman/grad.hndts/Luroth.pdf), Math 250A, PDF of September 24, 2025, exercise (1) and its convention for reduced fractions, and exercise (5), p. 1; the root calculation is stated there for nonconstant $u$.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Lemma 9.24, p. 118, for a nonconstant rational function.
- Pinned formal statement: [RatFunc.minpolyX_aeval_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/IntermediateField.lean#L61 "RatFunc.minpolyX_aeval_X").
- Constant-input convention: [RatFunc.C_minpolyX](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/IntermediateField.lean#L58 "RatFunc.C_minpolyX").
