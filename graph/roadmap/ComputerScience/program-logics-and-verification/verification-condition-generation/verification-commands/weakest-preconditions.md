# Weakest preconditions of verification commands

For a loop-free verification command $C$ and a first-order postcondition $Q$, define $W(C,Q)$ by structural recursion. In these equations $e$ and $B$ are total; substitution replaces free occurrences only and avoids capture. The quantifier introduced by `havoc` ranges over **all** integers, the sort of $x$.

$$
\begin{aligned}
W(x:=e,Q) &= Q[e/x],\\
W(\mathsf{havoc}\ x,Q) &= \forall x.\,Q,\\
W(\mathsf{assert}\ B,Q) &= B\land Q,\\
W(\mathsf{assume}\ B,Q) &= B\Rightarrow Q,\\
W(C;D,Q) &= W(C,W(D,Q)),\\
W(C\mathbin{\sqcup}D,Q) &= W(C,Q)\land W(D,Q).
\end{aligned}
$$

Here $C\mathbin{\sqcup}D$ (written `C [] D` in code) may execute either branch. The conjunction checks both branches even when their successful results differ. For every $Q$, the preconditions of `assume false` and `assert false` are **equivalent** to `true` and `false`, respectively; the equations produce formulas, up to renaming bound variables.

## Depends on

- [Executions of verification commands](executions.md)

## Proof depends on

Definition by structural recursion; no separate proof prerequisites.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.1, the six equations for the weakest precondition of a guarded command, specialized to integer variables.
- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §3, “Assignment”, pp. L11.4–L11.5: the substitution in the weakest precondition of an assignment is capture-avoiding and renames bound variables as needed.
