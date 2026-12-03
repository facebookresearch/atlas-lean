# Final-state strongest postcondition

Fix an IMP command $c$. Let $R_c(s,t)$ mean that $c$ started in $s$ terminates in $t$. The semantic strongest postcondition for initial assertion $P$ is the predicate on final stores

$$
\mathrm{SP}_c(P)(t)\quad\Longleftrightarrow\quad
\exists s.\ P(s)\land R_c(s,t).
$$

The initial store is existentially quantified. A final store with no predecessor satisfying $P$ is excluded. If there is no terminating run from any store in $P$, the image is empty. This defines a set of stores; it does not assume every such set can be expressed by a formula in a particular assertion language.

## Depends on

- [Relational denotation of an IMP command](../../../programming-language-semantics/denotational-semantics-of-imp/denote.md)

## Proof depends on

Definition only.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, clauses (i) and (ii) and their combined semantic equation.
