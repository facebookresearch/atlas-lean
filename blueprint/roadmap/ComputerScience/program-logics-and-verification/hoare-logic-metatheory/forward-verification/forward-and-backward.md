# Forward and backward characterizations of a partial-correctness triple

Let $c$ be an IMP command, $R_c$ its input/output relation on terminating executions, and $P,Q$ predicates on stores. Write $\mathrm{SP}_c(P)$ for the strongest postcondition and $\mathrm{wlp}_c(Q)$ for the weakest liberal precondition. Then

$$
\mathrm{SP}_c(P)\subseteq Q
\quad\Longleftrightarrow\quad \{P\}\ c\ \{Q\}\text{ is valid}
\quad\Longleftrightarrow\quad P\subseteq\mathrm{wlp}_c(Q).
$$

In particular $\mathrm{SP}_c(P)$ is itself a valid postcondition, and entails every other valid postcondition for $P$ and $c$. This concerns final states, not the intermediate configurations of a diverging run. It makes no termination claim.

## Depends on

- [Final-state strongest postcondition](final-image.md)
- [Validity of a Hoare triple](../../hoare-logic/valid.md)
- [Weakest liberal precondition](../../hoare-logic/wlp.md)

## Proof depends on

Each condition says: for every pair of stores related by a terminating execution, membership of the initial store in $P$ implies membership of the final store in $Q$. For the strongest-postcondition claim take $Q$ to be the final-state image itself.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §§2–3 and 5–6, the semantic characterizations and the equivalence of forward and backward validity for partial correctness.
