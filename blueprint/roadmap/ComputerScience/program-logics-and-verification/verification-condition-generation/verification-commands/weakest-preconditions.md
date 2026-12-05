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

Here $C\mathbin{\sqcup}D$ (written `C [] D` in code) may execute either branch. The conjunction checks both branches even when their successful results differ. For every $Q$, `assume false` gives the precondition `true`; `assert false` gives `false`.

## Depends on

- [Executions of verification commands](executions.md)

## Proof depends on

Definition by structural recursion; no separate proof prerequisites.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.1, the six equations for the weakest precondition of a guarded command, specialized to integer variables.
