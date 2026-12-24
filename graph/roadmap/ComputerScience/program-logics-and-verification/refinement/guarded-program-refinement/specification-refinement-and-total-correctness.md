# Specification refinement and total correctness

Let $c$ be a program in the guarded-command language, with state space $\Sigma$ and total-correctness weakest precondition $\mathrm{wp}$.
For all predicates $P,Q\subseteq\Sigma$, the program refines the whole-state specification $[P,Q]$ exactly when
it guarantees normal termination in $Q$ from every state in $P$:

$$
[P,Q]\sqsubseteq c \quad\Longleftrightarrow\quad P\subseteq\mathrm{wp}(c,Q).
$$

The statement includes the cases $P=\varnothing$ and $Q=\varnothing$.

## Depends on

- [Guarded commands](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/guarded-commands-and-weakest-preconditions/guarded-commands.md)
- [Weakest preconditions of guarded commands](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/guarded-commands-and-weakest-preconditions/weakest-preconditions-of-guarded-commands.md)
- [Monotone predicate transformers](monotone-predicate-transformers.md)
- [Whole-state specification statements](whole-state-specifications.md)
- [Refinement of guarded programs](guarded-program-order.md)

## Proof depends on

None.

## Sources

- C. Morgan, *The specification statement*, *ACM Transactions on Programming Languages and Systems* 10(3), 1988, pp. 403–419 (not read; unverified); read in the reprint in C. Morgan, K. Robinson and P. Gardiner, [*On the Refinement Calculus*](http://www.cs.ox.ac.uk/files/3391/PRG70.pdf), Technical Monograph PRG-70, Oxford University Computing Laboratory, 1988, pp. 7–30: §4, opening paragraph, Lemmas 2 and 3 and Theorem 3, pp. 15–17, with every variable in the frame and no initial variables, for the equivalence and its proof; §2.1, Definition 1, p. 10, and §3, Definition 6, p. 13, for the specification and the refinement order.
- E. W. Dijkstra, *Guarded commands, non-determinacy and formal derivation of programs*, [author's manuscript EWD472](https://www.cs.utexas.edu/~EWD/ewd04xx/EWD472.PDF), §3.1, manuscript p. 4, property 2 and the meaning of $\mathrm{wp}$, for the monotonicity used in the proof. Journal edition, *Communications of the ACM* 18(8), 1975, pp. 453–457 (not read; unverified).
