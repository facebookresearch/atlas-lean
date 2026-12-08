# Forward and backward characterizations of a partial-correctness triple

Let $c$ be an IMP command, $R_c$ its relational denotation, and $P,Q$ predicates on stores. Write $\mathrm{SP}_c(P)=\mathrm{SP}_{R_c}(P)$ for the image of $P$ under that relation, and $\mathrm{wlp}_c(Q)$ for the weakest liberal precondition. Then

$$
\mathrm{SP}_c(P)\subseteq Q
\quad\Longleftrightarrow\quad \{P\}\ c\ \{Q\}\text{ is valid}
\quad\Longleftrightarrow\quad P\subseteq\mathrm{wlp}_c(Q).
$$

In particular $\mathrm{SP}_c(P)$ is itself a valid postcondition, and entails every other valid postcondition for $P$ and $c$. This concerns final states, not the intermediate configurations of a diverging run. It makes no termination claim.

## Depends on

- [Final-state strongest postcondition](final-image.md)
- [Relational denotation of IMP commands](../../../../programming-languages/operational-and-denotational-semantics/denotational-semantics-of-imp/denote.md)
- [Validity of a Hoare triple](../../hoare-logic/valid.md)
- [Weakest liberal precondition](../../hoare-logic/wlp.md)

## Proof depends on

- [Agreement of the denotational and big-step semantics of IMP](../../../../programming-languages/operational-and-denotational-semantics/denotational-semantics-of-imp/iff-big-step.md): a pair belongs to $R_c$ exactly when it is related by a big-step execution of $c$. Using this equivalence, all three conditions say that every such pair with initial store in $P$ has final store in $Q$. Taking $Q$ to be the image itself gives validity of the strongest postcondition.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §§2–3 and 5–6, the semantic characterizations and the equivalence of forward and backward validity for partial correctness.
