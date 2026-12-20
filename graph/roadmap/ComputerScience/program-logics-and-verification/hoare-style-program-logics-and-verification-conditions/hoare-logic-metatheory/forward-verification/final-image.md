# Final-state strongest postcondition

Let a program be interpreted by a relation $R$ between initial and final stores, a set of pairs of stores. The semantic strongest postcondition for initial assertion $P$ is the image of $P$ under $R$, the predicate on final stores

$$
\operatorname{SP}_R(P)(t)\quad\Longleftrightarrow\quad
\exists s.\ P(s)\land R(s,t).
$$

Write $\operatorname{SP}_c$ when $R$ is the relation denoted by a program $c$. For [IMP](../../../../programming-language-semantics/the-imp-language/denotational-semantics-of-imp/denote.md), this relation describes terminating executions. The initial store is existentially quantified. A final store with no predecessor satisfying $P$ is excluded; if there is no terminating run from $P$, the image is empty. This defines a set of stores, without assuming every such set can be expressed by a formula in a particular assertion language. Mathlib states this as `SetRel.image`, with both carriers taken to be the type of stores: `SetRel.mem_image` gives membership in `R.image P` as the existence of some `s ∈ P` with `(s, t) ∈ R`.

## Expansion

Statement prerequisites:

The definition uses a binary relation and a predicate; IMP is an instance, not a hypothesis.

Proof prerequisites:

Definition only.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, clauses (i) and (ii) and their combined relational equation.
