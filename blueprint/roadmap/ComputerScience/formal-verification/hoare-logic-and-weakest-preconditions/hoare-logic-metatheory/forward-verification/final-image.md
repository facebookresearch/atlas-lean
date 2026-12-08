# Final-state strongest postcondition

Let a program be interpreted by a relation $R$ between initial and final stores. The semantic strongest postcondition for initial assertion $P$ is the predicate on final stores

$$
\operatorname{SP}_R(P)(t)\quad\Longleftrightarrow\quad
\exists s.\ P(s)\land R(s,t).
$$

Write $\operatorname{SP}_c$ when $R$ is the relation denoted by a program $c$. For [IMP](../../../../programming-languages/operational-and-denotational-semantics/denotational-semantics-of-imp/denote.md), this relation describes terminating executions. The initial store is existentially quantified. A final store with no predecessor satisfying $P$ is excluded; if there is no terminating run from $P$, the image is empty. This defines a set of stores, without assuming every such set can be expressed by a formula in a particular assertion language.

## Depends on

The definition uses a binary relation and a predicate; IMP is an instance, not a hypothesis.

## Proof depends on

Definition only.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, clauses (i) and (ii) and their combined relational equation.
