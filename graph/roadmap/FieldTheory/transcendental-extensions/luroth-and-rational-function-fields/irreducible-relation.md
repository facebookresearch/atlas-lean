# The reduced relation polynomial over the generated field is irreducible

Let $K$ be a field and $u$ a nonconstant element of $K(t)$. Write
$u=P(t)/Q(t)$ with $P,Q\in K[t]$ relatively prime and $Q$ monic. Then

$$
P(T)-uQ(T)\quad\text{is irreducible in } K(u)[T].
$$

Here $u$ is a coefficient and $T$ is the polynomial variable. The assertion concerns
the displayed polynomial itself; no normalization of its leading coefficient is
required.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Lemma 9.24, p. 118, for irreducibility over $K(u)$.
- George M. Bergman, [*Lüroth’s Theorem, and some related results, developed as a series of exercises*](https://math.berkeley.edu/~gbergman/grad.hndts/Luroth.pdf), Math 250A, exercise (10), p. 2, asks for irreducibility over $K(u)$ and gives a hint.
- Pinned formal statement: [RatFunc.irreducible_minpolyX](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/IntermediateField.lean#L152 "RatFunc.irreducible_minpolyX").
