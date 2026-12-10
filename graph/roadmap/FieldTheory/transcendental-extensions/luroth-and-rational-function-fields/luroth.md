# Lüroth’s theorem for intermediate fields of a rational function field

Let $E$ be any intermediate field $K\subseteq E\subseteq K(t)$ of the rational
function field in one indeterminate over a field $K$. Define $u_E$ by the following
choice. For $E=K$, take $u_E=0$. Otherwise, take a chosen coefficient outside $K$ of
the monic minimal polynomial of $t$ over $E$, regarded as an element of $K(t)$.
Then

$$
E=K(u_E).
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Theorem 9.19, p. 117, and its proof, pp. 119–120, for $E$ strictly larger than $K$ and the coefficient construction; the theorem does not prescribe a generator for $E=K$.
- Pinned formal statement: [RatFunc.Luroth.eq_adjoin_generator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Luroth.lean#L482 "RatFunc.Luroth.eq_adjoin_generator").
- Choice of generator: [RatFunc.Luroth.generator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Luroth.lean#L83 "RatFunc.Luroth.generator").
