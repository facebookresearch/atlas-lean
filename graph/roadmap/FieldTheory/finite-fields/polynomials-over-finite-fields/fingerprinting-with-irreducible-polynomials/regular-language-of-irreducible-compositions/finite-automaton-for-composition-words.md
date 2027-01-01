# A finite automaton for irreducible quadratic compositions

Let $q$ be an odd prime power. Choose any set $S$ of monic quadratic polynomials in $\mathbb F_q[x]$ and use its members as letters. A word $w=f_1\cdots f_k$ in $S^*$ represents the formal polynomial

$$
\pi(w)=f_1\circ\cdots\circ f_k,
$$

with $f_1$ outermost. For the empty word $\varepsilon$, put $\pi(\varepsilon)=x$.

The language

$$
\mathcal I_S=\{w\in S^*: \pi(w)\text{ is irreducible in }\mathbb F_q[x]\}
$$

is regular: there is a deterministic finite automaton over $S$ that accepts exactly these words, regardless of their length. In particular it accepts $\varepsilon$, since $x$ is irreducible. The letters need not themselves be irreducible. Membership is tested on words by their associated polynomials; no uniqueness of a word representing a polynomial is required.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the coefficient field of odd order, and [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies the ring from which the monic quadratic letters are chosen.
- [Composition of regular functions](../../../../../Algebra/polynomials/polynomial-maps-between-affine-spaces/comp.md) specializes to substitution of univariate polynomials; [Irreducible elements in a monoid](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) gives the factorization condition in the polynomial ring, not a condition on the induced functions on field elements.
- [Kleene's theorem](../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md) identifies regularity over a finite alphabet with recognition by a deterministic automaton having finitely many states.

## Proof depends on

- Writing $f_i(x)=(x-a_i)^2-b_i$, Proposition 3.3 (v3, p. 3) tests a nonempty word by requiring $b_1$ and each $(f_1\circ\cdots\circ f_{j-1})(-b_j)$ for $2\le j\le k$ to be nonsquares in $\mathbb F_q$.
- The automaton of Definition 3.6 (v3, p. 4) reads from the right starting at an accepting state: it stores $-b_k$ on reading $f_k$, tests $b_k$ if that is the only letter, and otherwise applies $f_{k-1},\ldots,f_1$ in that order and tests the final value for nonsquareness.
- In the proof of Theorem 3.8 (v3, pp. 4–5), [The determinized reversal accepts the reversed language](../../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/brzozowski-s-algorithm/rev-det-accepts.md) gives a left-to-right automaton for that last test, and deleting its rejecting states makes a word acceptable precisely when every prefix passes.

## Expansion

Formalize the word-to-polynomial map, including its value on the empty word, and construct a finite automaton recognizing the words whose images are irreducible.

## Related results

- [A uniform upper bound on the number of dynamically irreducible quadratic families](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/critical-values-of-polynomials/counting-dynamically-irreducible-families/uniform-family-count.md) bounds, for large $q$, how many alphabets of a given size $r\ge 2$ have only irreducible nonempty words; the regularity theorem allows an arbitrary alphabet of monic quadratics.

## Sources

- Andrea Ferraguti, Giacomo Micheli and Reto Schnyder, [*Irreducible compositions of degree two polynomials over finite fields have regular structure*](https://doi.org/10.1093/qmath/hay015), *The Quarterly Journal of Mathematics* **69** (2018), no. 3, 1089–1099. Locators for [arXiv:1701.06040v3](https://arxiv.org/abs/1701.06040v3): alphabet and composition map, pp. 1–2; Proposition 3.3, p. 3; Definition 3.6, p. 4; Theorem 3.8 and proof, pp. 4–5.
