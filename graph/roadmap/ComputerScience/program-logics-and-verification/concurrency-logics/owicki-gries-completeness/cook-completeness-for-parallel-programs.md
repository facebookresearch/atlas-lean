# Cook completeness for shared-variable parallel programs

Apt and Olderog credit Owicki with completeness of the Owicki–Gries method with auxiliary variables in Cook's sense. The issue here is the precise form of the elimination rule.

Let $\mathcal S$ be the class of all blocks $[S_1\parallel\cdots\parallel S_n]$, where each block specifies its own finite list of $n\ge 1$ sequential components. Components may share variables. Use while programs with atomic assignments and $\mathbf{await}\ b\ \mathbf{then}\ T\ \mathbf{end}$, with no parallel composition inside a component. An await blocks while its guard $b$ is false and otherwise runs its body $T$ atomically. The components interleave. Assertions belong to a first-order language $L$ supplying the program symbols.

**Survey statement.** For every interpretation $I$ in which $L$ defines the strongest postcondition of every assertion and every program in $\mathcal S$, let $P,Q$ be $L$-assertions and $S\in\mathcal S$. If every terminating run of $S$ from a state satisfying $P$ in $I$ ends in a state satisfying $Q$ in $I$, then $\{P\}\,S\,\{Q\}$ is derivable by the method, with all formulas true in $I$ available for consequence. The method uses Hoare's sequential rules, the await rule, parallel composition of interference-free proof outlines and elimination of auxiliary variables.

The statement is not claimed for the [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md). In that formulation $T$ contains neither loops nor awaits. A variable in the auxiliary set may occur only in assignments to members of that set, and no member may be free in the postcondition. The rule deletes those assignments and changes nothing else. Matching the survey statement needs a stronger reduction, such as [Reduction of true-guarded assignments](reduction-of-true-guarded-assignments.md), which also turns a selected $\mathbf{await}\ \mathrm{true}\ \mathbf{then}\ y:=t\ \mathbf{end}$ into $y:=t$.

**Deletion alone is not enough.** Let the domain be $\{0,1,2\}$, with a constant for each element and the cyclic successor $\operatorname{succ}$. Every set of states over finitely many variables is definable, so $L$ is expressive. Let $A$ be the component $x:=\operatorname{succ}(x)$ and $B$ the component $x:=0$. From $x=1$ the block $[A\parallel B]$ ends with $x=0$ or $x=1$, so $\{x=1\}\,[A\parallel B]\,\{x\ne2\}$ is valid.

Suppose that it is derived by deleting auxiliary assignments from an instrumented block. Deletion keeps every await, so $A$ and $B$ are bare assignments in the instrumented block too, and the auxiliary updates around them are separate steps. Take the proof outlines and start with $x=1$. The updates before $A$ and before $B$ lead to a state $\sigma$ with $x=1$ that satisfies the assertions in front of both. Run $B$ and then $A$. By interference freedom the assertion in front of $A$ still holds after $B$, and as $\operatorname{succ}(0)=1$ the two steps end in $\sigma$ again, where the assertion after $B$ now holds. The assertion in front of $A$ holds at $\sigma$ as well. So one more step $A$ ends, by local correctness and interference freedom, in a state with $x=2$ that satisfies the assertions after $A$ and after $B$. The remaining auxiliary updates do not change $x$, so the postcondition would hold with $x=2$, a contradiction.

## Depends on

- [Relative completeness in the sense of Cook](cook-completeness.md)
- [Final-state strongest postcondition](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/forward-verification/final-image.md)
- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Interference freedom of proof outlines](../owicki-gries-proof-outlines/interference-freedom-of-proof-outlines.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)
- [Reduction of true-guarded assignments](reduction-of-true-guarded-assignments.md)

## Proof depends on

- [History instrumentation of parallel components](history-instrumentation.md), for the natural-number construction only.
- [Reachable states at component control points](reachable-state-annotations.md), for the natural-number construction only.
- [Initial states of reachability outlines](initial-states-of-reachability-outlines.md), for the natural-number construction only.
- [Local correctness of reachability outlines](local-correctness-of-reachability-outlines.md), for the natural-number construction only.
- [Interference freedom of reachability outlines](interference-freedom-of-reachability-outlines.md), for the natural-number construction only.
- [Final states of reachability outlines](final-states-of-reachability-outlines.md), for the natural-number construction only.
- [Defining equations of auxiliary-assignment deletion `S_A`](auxiliary-deletion-spec.md), for the exact syntax after deletion.

## Expansion

- Identify how the proof records progress in an arbitrary expressive interpretation, without presupposing codes for finite histories in its domain.
- Show which strongest postconditions define the assertions at component control points, including interference and exit conditions, or give the source's alternative construction.
- Replace literal deletion by a reduction that also removes true await guards: after deleting a history update, an originally bare assignment can still have such a guard. State the exact convention needed for derivability and compare it with the rule in [Owicki's calculus for arithmetic parallel programs](arithmetic-parallel-calculus.md).

## Related topics

- [Relative completeness of Owicki's calculus over the natural numbers](arithmetic-relative-completeness.md)
- [Auxiliary variables are needed for shared-variable parallelism](auxiliary-variables-are-needed-for-shared-vars.md)

## Sources

- K. R. Apt and E.-R. Olderog, [*Fifty years of Hoare's Logic*](https://arxiv.org/pdf/1904.03917v1), author version arXiv:1904.03917v1 (2019), §§4.1–4.2, pp. 13–15 (truth and Cook completeness), §8.1, pp. 34–37 (parallel syntax, interference freedom, auxiliary variables and await), p. 38 (completeness and attribution to Owicki). Journal edition, [*Formal Aspects of Computing* 31(6), 751–807 (2019)](https://doi.org/10.1007/s00165-019-00501-3) (not read; unverified).
- S. Owicki, [*A consistent and complete deductive system for the verification of parallel programs*](https://doi.org/10.1145/800113.803634), STOC 1976, ACM, pp. 73–86, cited as [Owi76] by Apt and Olderog, §8.1 (not read; unverified).
- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), IPDPS 2001, IEEE, author copy, §2.1, p. 3 (restriction on await bodies and atomic assignments), §§3–3.2, pp. 4–6 (history updates, reachable states and reduction). [Proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), 219–232, §2, pp. 220–222 (standard interpretation and reduction), §4, pp. 224–226 (instrumentation and use of reduction).
