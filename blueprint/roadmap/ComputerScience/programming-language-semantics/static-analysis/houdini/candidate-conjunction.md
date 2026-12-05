# Inductiveness of a candidate conjunction

Let $I$ be the possible entry stores, $G$ a loop guard, and $T(s,t)$ a completed loop-body step. For a finite set $A$ of candidate predicates, put $J_A(s)=\bigwedge_{a\in A}a(s)$, taking the empty conjunction to be true. This conjunction is inductive at the loop head when both obligations hold:

$$
\begin{aligned}
&\forall s.\ I(s)\Rightarrow J_A(s),\\
&\forall s,t.\ J_A(s)\land G(s)\land T(s,t)\Rightarrow J_A(t).
\end{aligned}
$$

The preservation obligation may use the **whole** current conjunction, even when checking a single candidate after the body step. This statement concerns normal loop-head states, not termination or absence of faults within the body.

## Depends on

- [Safety by inductive invariants](../../../program-logics-and-verification/safety-verification/safety-by-inductive-invariants.md)

## Proof depends on

Definition only. The loop-head transition is the guard restricted body relation.

## Sources

- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–9 on initiation and preservation of a set of candidate loop invariants.
