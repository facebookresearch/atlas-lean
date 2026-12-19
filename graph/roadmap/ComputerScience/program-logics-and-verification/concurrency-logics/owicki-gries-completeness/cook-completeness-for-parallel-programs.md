# Cook completeness for shared-variable parallel programs

Apt and Olderog credit Owicki with completeness of the Owicki–Gries method with auxiliary variables in Cook's sense. The issue here is the precise form of the elimination rule.

Let $\mathcal S$ be the class of all blocks $[S_1\parallel\cdots\parallel S_n]$, where each block specifies its own finite list of $n\ge 1$ sequential components. Components may share variables. Use while programs with atomic assignments and $\mathbf{await}\ b\ \mathbf{then}\ T\ \mathbf{end}$, with no parallel composition inside a component. An await blocks while its guard $b$ is false and otherwise runs its body $T$ atomically. The components interleave. Assertions belong to a first-order language $L$ supplying the program symbols.

**Survey statement.** For every interpretation $I$ in which $L$ defines the strongest postcondition of every assertion and every program in $\mathcal S$, let $P,Q$ be $L$-assertions and $S\in\mathcal S$. If every terminating run of $S$ from a state satisfying $P$ in $I$ ends in a state satisfying $Q$ in $I$, then $\{P\}\,S\,\{Q\}$ is derivable by the method, with all formulas true in $I$ available for consequence. The method uses Hoare's sequential rules, the await rule, parallel composition of interference-free proof outlines and elimination of auxiliary variables.

The precise target here is to match that statement to the [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md). In this formulation $T$ contains neither loops nor awaits. A variable in the auxiliary set may occur only in assignments to members of that set, and no member may be free in the postcondition. The rule deletes those assignments.

## Depends on

- [Relative completeness in the sense of Cook](cook-completeness.md)
- [Final-state strongest postcondition](../../hoare-logic-metatheory/forward-verification/final-image.md)
- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Proof outlines and interference freedom](../proof-outlines-and-interference-freedom.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)

## Proof depends on

- [Reachability annotations give interference-free proof outlines](reachability-annotations-are-interference-free.md), for the natural-number construction only.
- [Defining equations of auxiliary-assignment deletion `S_A`](auxiliary-deletion-spec.md), for the exact syntax after deletion.

## Expansion

- Identify how the proof records progress in an arbitrary expressive interpretation, without presupposing codes for finite histories in its domain.
- Show which strongest postconditions define the assertions at component control points, including interference and exit conditions, or give the source's alternative construction.
- Check the last rule against literal deletion: after deleting a history update, an originally bare assignment can still have a true await guard. Establish the exact reduction convention needed for derivability, distinguishing it from the rule in [Owicki's calculus for arithmetic parallel programs](arithmetic-parallel-calculus.md).

## Related topics

- [Relative completeness of Owicki's calculus over the natural numbers](arithmetic-relative-completeness.md)
- [Auxiliary variables are needed for shared-variable parallelism](auxiliary-variables-are-needed-for-shared-vars.md)

## Sources

- K. R. Apt and E.-R. Olderog, [*Fifty years of Hoare's Logic*](https://arxiv.org/pdf/1904.03917v1), author version arXiv:1904.03917v1 (2019), §§4.1–4.2, pp. 13–15 (truth and Cook completeness), §8.1, pp. 34–37 (parallel syntax, interference freedom, auxiliary variables and await), p. 38 (completeness and attribution to Owicki). Journal edition, [*Formal Aspects of Computing* 31(6), 751–807 (2019)](https://doi.org/10.1007/s00165-019-00501-3) (not read; unverified).
- S. Owicki, [*A consistent and complete deductive system for the verification of parallel programs*](https://doi.org/10.1145/800113.803634), STOC 1976, ACM, pp. 73–86, cited as [Owi76] by Apt and Olderog, §8.1 (not read; unverified).
- L. Prensa Nieto, [*Completeness of the Owicki-Gries System for Parameterized Parallel Programs*](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), IPDPS 2001, IEEE, author copy, §2.1, p. 3 (restriction on await bodies and atomic assignments), §§3–3.2, pp. 4–6 (history updates, reachable states and reduction). [Proceedings edition](https://doi.org/10.1109/IPDPS.2001.925138), pp. 1534–1541 (not read; unverified).
- K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), *Acta Informatica* 15 (1981), 219–232, §2, pp. 220–222 (standard interpretation and reduction), §4, pp. 224–226 (instrumentation and use of reduction).
