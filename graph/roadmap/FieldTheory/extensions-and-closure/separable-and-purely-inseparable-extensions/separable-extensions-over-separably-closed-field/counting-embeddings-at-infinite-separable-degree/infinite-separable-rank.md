# The embedding count of a separable extension of infinite degree

Let $E/F$ be a separable algebraic extension of fields. Suppose the dimension of $E$ as an $F$-vector space is an infinite cardinal $\kappa$. Write $\overline E$ for an algebraic closure of $E$. The set of field embeddings $E\to\overline E$ that fix $F$ has cardinality

$$2^\kappa.$$

Here $2^\kappa$ is the cardinality of the power set of a basis of $E$ over $F$. The hypothesis includes countably infinite degree. The embeddings need not have image in $E$ itself.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Example 7.17, pp. 99–100, for the uncountable automorphism group of an algebraic closure of a finite prime field. This example is not a proof of the general embedding count.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.Emb.cardinal_eq_two_pow_rank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/CardinalEmb.lean#L318 "Field.Emb.cardinal_eq_two_pow_rank").
