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

For example, $W(\mathsf{assert}\ B,\mathsf{true})$ is $B\land\mathsf{true}$, not syntactically $B$. After `havoc x`, the command `assume x > 0; assert x > 0` requires $\forall x.\,x>0\Rightarrow(x>0\land\mathsf{true})$, which is valid. Without the assumption it requires $\forall x.\,(x>0\land\mathsf{true})$, refuted by the choice $0$. Avoiding capture matters once `havoc` has introduced a quantifier: $W(x:=y;\ \mathsf{havoc}\ y,\ x=y)$ is $(\forall y.\,x=y)[y/x]$, that is $\forall y'.\,y=y'$ after renaming the bound variable, which is false; replacing $x$ by $y$ without renaming would give $\forall y.\,y=y$, which is valid.

## Depends on

- [Executions of verification commands](executions.md)

## Proof depends on

Definition by structural recursion; no separate proof prerequisites.

## Sources

- Peter Müller, [*Building Deductive Program Verifiers*](https://pm.inf.ethz.ch/publications/Mueller19.pdf), §2.1, the six equations for the weakest precondition of a guarded command, specialized to integer variables.
- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §3, “Assignment”, pp. L11.4–L11.5: the substitution in the weakest precondition of an assignment is capture-avoiding and renames bound variables as needed.
