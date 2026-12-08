# Inductiveness of a candidate conjunction

Fix a type of stores $S$, an entry predicate $I$ and a guard $G$ on $S$, and a relation $T(s,t)$ for a normally completed body step. Let $C$ be a finite set of **candidate names**, with an interpretation $p_i:S\to\mathrm{Prop}$ for each $i\in C$. Names, not predicate functions, are compared for membership. Distinct names may have the same interpretation. For $A\subseteq C$, put $J_A(s)\iff\forall i\in A.\ p_i(s)$. In particular $J_\varnothing$ is true.

The conjunction is inductive at the loop head exactly when both obligations hold:

$$
\begin{aligned}
&\forall s.\ I(s)\Rightarrow J_A(s),\\
&\forall s,t.\ J_A(s)\land G(s)\land T(s,t)\Rightarrow J_A(t).
\end{aligned}
$$

The source of a preservation check satisfies **all** active candidates. Inductiveness here concerns normal loop-head states, not termination or absence of faults within the body.

## Depends on

- [Safety by inductive invariants](../../../../formal-verification/refinement-and-safety-verification/safety-verification/part-02/safety-by-inductive-invariants.md)

## Proof depends on

Definition only. The loop-head transition is the guard restricted body relation.

## Sources

- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–9 on initiation and preservation of a set of candidate loop invariants.
