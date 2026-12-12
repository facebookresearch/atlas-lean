# Passing to the relative separable subfield preserves the embedding count

Let $E/F$ be an algebraic extension, and let $S$ be the subfield of elements of $E$ that are separable over $F$. For an extension field $L$ of $F$, write $\operatorname{Emb}_F(L)$ for the set of field embeddings $L\to\overline L$ that fix $F$, where $\overline L$ is an algebraic closure of $L$.

Then

$$|\operatorname{Emb}_F(S)|=|\operatorname{Emb}_F(E)|.$$

The field $S$ is taken inside $E$. The two embedding sets need not have the same domain or codomain; the assertion is equality of their cardinalities. There is no finite-degree or normality hypothesis.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.15, p. 39, for the subfield of separable elements and the definition of separable degree in finite extensions. The general cardinal statement is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.Emb.cardinal_separableClosure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/Basic.lean#L490 "Field.Emb.cardinal_separableClosure").
