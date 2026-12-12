# Eliminating refuted candidates

For an active subset $A$ of the finite candidates $C$, define the exact check on an individual candidate $i$ by

$$
\begin{aligned}
\operatorname{keep}(A,i)\iff {} & (\forall s.\ I(s)\Rightarrow p_i(s))\\
 &{}\land (\forall s,t.\ J_A(s)\land G(s)\land T(s,t)\Rightarrow p_i(t)).
\end{aligned}
$$

A round returns $K(A)=\{i\in A\mid\operatorname{keep}(A,i)\}$. All candidates in a round are checked against the **same** active set $A$.

Start at $A_0=C$ and set $A_{n+1}=K(A_n)$. Stop at the first equality $A_{n+1}=A_n$ and return $A_n$; this test also applies at $n=0$. One round is one application of $K$, not one solver call per candidate. A predicate on arbitrary stores need not be decidable; to run the filter one needs a checker that decides the displayed obligations, not merely a finite list of candidate names. Dropping a candidate on an inconclusive check need not compute this operator.

## Depends on

- [Inductiveness of a candidate conjunction](candidate-conjunction.md)

## Proof depends on

Definition by filtering the current set and iterating the resulting map.

## Sources

- Cormac Flanagan, Rajeev Joshi and K. Rustan M. Leino, [*Annotation Inference for Modular Checkers*](https://rjoshi.org/bio/papers/IPL2001.pdf), *Information Processing Letters* (2001), §§1–2, the contracting and monotone checker (Ch0–Ch1) and its fixed-point iteration.
- Cormac Flanagan and K. Rustan M. Leino, [*Houdini, an Annotation Assistant for ESC/Java*](https://users.soe.ucsc.edu/~cormac/papers/fme01.pdf), FME 2001, §2 (candidate elimination, not a completeness claim about the implementation).
- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–8, the checking algorithm and termination bound.
