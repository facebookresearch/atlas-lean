# Whole-state specification statements

Let $P,Q\subseteq\Sigma$ be predicates on a state space $\Sigma$. In the specification statement
$[P,Q]$, the precondition $P$ refers only to the initial state and the postcondition $Q$ only to the final state.
The frame permits the entire state to change. The meaning of $[P,Q]$ is the predicate transformer

$$
[P,Q]\,(R)=
\begin{cases}
P & \text{if } Q\subseteq R,\\
\varnothing & \text{otherwise}
\end{cases}
\qquad (R\subseteq\Sigma).
$$

This definition includes $Q=\varnothing$: the first case then applies to every $R$, including $\varnothing$.

## Depends on

- [Monotone predicate transformers](monotone-predicate-transformers.md)

## Proof depends on

None.

## Sources

- C. Morgan, [*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/), second edition, 1998 web text, §1.4.3, p. 5 (frame), §1.7, Definition 1.4, p. 10 (feasibility), and §23.3.2, Definition 23.2, p. 251 (weakest precondition), with every variable in the frame and no initial variables in the postcondition.
- C. Morgan, *The specification statement*, *ACM Transactions on Programming Languages and Systems* 10(3), 1988, pp. 403–419 (not read; unverified); read in the reprint in C. Morgan, K. Robinson and P. Gardiner, [*On the Refinement Calculus*](http://www.cs.ox.ac.uk/files/3391/PRG70.pdf), Technical Monograph PRG-70, Oxford University Computing Laboratory, 1988, §2.1, Definition 1, p. 10, for the simple specification statement, whose weakest precondition quantifies the postcondition over all program variables.
- V. Preoteasa, [*Algebra of Monotonic Boolean Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive of Formal Proofs*, 2011, release of 26 October 2026: the assertion followed by the postcondition in `Statements.thy`, `hoare_refinement`, line 222. The two cases use `assert_fun` in `Mono_Bool_Tran.thy`, line 432, and `post_fun` and `post_MonoTran` in `Mono_Bool_Tran_Algebra.thy`, lines 771–798, on the powerset of $\Sigma$.
