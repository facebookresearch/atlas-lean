# Counting embeddings by the separable degree

Let $E/F$ be an algebraic extension. Let $S$ consist of the elements of $E$ separable over $F$, and put $\kappa=\dim_F S$, the separable degree of $E/F$ as a cardinal. If $\operatorname{Emb}_F(E)$ denotes the set of $F$-embeddings of $E$ into an algebraic closure of $E$, then

$$|\operatorname{Emb}_F(E)|=\begin{cases}\kappa,&\kappa<\aleph_0,\\[2pt]2^\kappa,&\aleph_0\leq\kappa.\end{cases}$$

The finite or infinite case is decided by $\kappa$, not by the dimension of the entire field $E$ over $F$. Neither separability of $E/F$ nor normality is required.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.15, p. 39, for the subfield of separable elements and the definition of separable degree in finite extensions. The general cardinal statement is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.Emb.cardinal_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/CardinalEmb.lean#L342 "Field.Emb.cardinal_eq").
