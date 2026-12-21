# When a linear translator gives a permutation

Let $K=\mathbb F_q$ be the subfield with $q$ elements in $E=\mathbb F_{q^n}$, where $q$ is a prime power and $n\ge1$. Take a function $f:E\to K$, a nonzero $\gamma\in E$, and $b\in K$. The hypothesis that $\gamma$ is a **linear translator with parameter $b$** means that

$$f(x+u\gamma)=f(x)+ub\qquad(x\in E,\ u\in K).$$

This is a condition on values of the function, not a requirement that $f$ be linear. Define $T:E\to E$ by $T(x)=x+\gamma f(x)$. If $b\ne-1$, then $T$ is bijective. If $b=-1$, each value in the image of $T$ has exactly $q$ preimages: the fiber through $x$ is $x+\gamma K$.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md)
- [Subfield](../../../../../Algebra/rings-and-fields/subfield.md)
- [Bijective function](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Linear translator of a finite-field function](linear-translator.md)

## Proof depends on

- [An injective map from a finite set to itself is surjective](../../../../../SetTheory/finite-sets/injective-self-map-finite-set-surjective.md), to pass from injectivity to a permutation of the finite field.

The collision argument uses the translator law with the scalar difference of two values of $f$; when $b=-1$, the same law makes $T$ constant on each translate of $\gamma K$.
- [Scalar constraint for a collision of a translator map](translator-collision-scalar.md), to constrain the difference of the two function values and place colliding inputs on the same translator line.
- [Constancy on translator lines at parameter minus one](translator-line-constancy.md), to show that every point on the line through an input belongs to its fiber.

## Related results

- [Permutation polynomial over a finite field](../is-permutation-polynomial.md)

## Sources

- Gohar M. Kyureghyan, [*Constructing permutations of finite fields via linear translators*](https://arxiv.org/pdf/0903.0743v2), arXiv:0903.0743v2 (8 May 2009), §2, equation (2), pp. 2–3, and Theorem 2(a)–(b) with its proof, pp. 4–5. Kyureghyan identifies this as a generalization of the prime-$q$ result of Charpin and Kyureghyan. Published in *Journal of Combinatorial Theory, Series A* 118 (2011), 1052–1061.
