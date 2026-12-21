# Lüroth's theorem

Let $F$ be a field and let $L = F(X)$ be a field generated over $F$ by one element $X$ that is transcendental over $F$,
that is, a root of no nonzero polynomial with coefficients in $F$. Every subfield $E$ of $L$ that contains $F$ and is
different from $F$ is of the form $E = F(u)$ for some $u \in L$ that is transcendental over $F$.

## Remarks

- For an intermediate field $E$ of $K(X)/K$ other than $K$, [RatFunc.Luroth.algEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Luroth.lean#L496 "RatFunc.Luroth.algEquiv") gives a $K$-algebra isomorphism from $K(X)$ to $E$. The formula [RatFunc.Luroth.algEquiv_X](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Luroth.lean#L506 "RatFunc.Luroth.algEquiv_X") identifies the image of $X$ as the chosen generator.
- For the field of rational functions $K(X)$ over a field $K$, Mathlib's
  [`RatFunc.Luroth.eq_adjoin_generator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Luroth.lean#L482 "RatFunc.Luroth.eq_adjoin_generator")
  proves that every intermediate field of $K(X)/K$ is generated over $K$ by one element, and
  [`RatFunc.Luroth.transcendental_generator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Luroth.lean#L107 "RatFunc.Luroth.transcendental_generator")
  that this generator is transcendental over $K$ when the intermediate field is not $K$.

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (September 2022), Chapter 9 (Transcendental Extensions),
  Theorem 9.19 (Lüroth), p. 117, with its proof on pp. 118–120,
  <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
