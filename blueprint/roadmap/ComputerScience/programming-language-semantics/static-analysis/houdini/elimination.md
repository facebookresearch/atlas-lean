# Eliminating refuted candidates

For an active subset $A$ of the finite candidates $C$, define the exact check on an individual candidate $i$ by

$$
\begin{aligned}
\operatorname{keep}(A,i)\iff {} & (\forall s.\ I(s)\Rightarrow p_i(s))\\
 &{}\land (\forall s,t.\ J_A(s)\land G(s)\land T(s,t)\Rightarrow p_i(t)).
\end{aligned}
$$

A round returns $K(A)=\{i\in A\mid\operatorname{keep}(A,i)\}$. All candidates in that round are checked against the **same** $A$. The operation is contracting, $K(A)\subseteq A$, and monotone: if $A\subseteq B$, then $J_B$ implies $J_A$, so every candidate that survives in $A$ also survives in $B$. Hence $K(A)=A$ precisely when $J_A$ is inductive.

Start at $A_0=C$ and set $A_{n+1}=K(A_n)$. Return $A_n$ at the first equality, including $n=0$. Equivalently, $A_{|C|}$ is already fixed: every unequal round strictly reduces the cardinality. Testing for equality after each round can require one final check in addition to the strict reductions. A predicate on arbitrary stores need not be decidable; to run the filter one needs a checker that decides the displayed obligations, not merely a finite list of candidate names. Treating “unknown” as a reason to drop a candidate need not compute this operator.

## Depends on

- [Inductiveness of a candidate conjunction](candidate-conjunction.md)

## Proof depends on

Membership in the round result includes membership in the old active set. Monotonicity uses the stronger conjunction only at the source of a body step. A strict subset of a finite set has smaller cardinality; once equality occurs, every later iterate repeats it.

## Sources

- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–8, the checking algorithm and termination bound.
- Cormac Flanagan and K. Rustan M. Leino, [*Houdini, an Annotation Assistant for ESC/Java*](https://users.soe.ucsc.edu/~cormac/papers/fme01.pdf), FME 2001, §2 (candidate elimination, not a completeness claim about the implementation).
- Cormac Flanagan, Rajeev Joshi and K. Rustan M. Leino, [*Annotation Inference for Modular Checkers*](https://rjoshi.org/bio/papers/IPL2001.pdf), §§1–2, the contracting and monotone checker (Ch0–Ch1) and its fixed-point iteration.
