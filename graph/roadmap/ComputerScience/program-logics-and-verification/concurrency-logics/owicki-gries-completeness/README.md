# Relative completeness of the Owicki–Gries method

Auxiliary variables, the Owicki–Gries proof system with their elimination rule, why they are indispensable for shared-variable parallelism, and the completeness of the system in the sense of Cook, with its history-variable reachability annotations and the parameterized extension.

## History and control points

The fixed-component construction uses a shared history rather than a counter updated at every step. The language has no atomic step that both tests a conditional or loop guard and assigns a counter. The history records the component and the previous program values at the actions specified below. Deleting the history updates leaves an originally unguarded assignment inside a true-guarded atomic region. Apt's reduction rule allows the wrapper around that single assignment to be removed as a separate step.

Source: L. Prensa Nieto, *Completeness of the Owicki-Gries System for Parameterized Parallel Programs*, IPDPS 2001, IEEE, [author copy](https://www-sop.inria.fr/lemme/Leonor.Prensa/publications/Compl.ps.gz), §§2.1, 3 and 3.1, pp. 3 and 5.

Source: K. R. Apt, [*Recursive Assertions and Parallel Programs*](https://ir.cwi.nl/pub/10270/10270D.pdf), Acta Informatica 15 (1981), 219–232, §2, p. 222, reduction rule.

## Pages

- [Emptied By](emptied-by.md)
- [Occurrence characterization of auxiliary variables](auxiliary-occurrence-spec.md)
- [Defining equations of auxiliary-assignment deletion `S_A`](auxiliary-deletion-spec.md)
- [Reduction of true-guarded assignments](reduction-of-true-guarded-assignments.md)
- [Auxiliary variables of a parallel program](auxiliary-variables-of-a-parallel-program.md)
- [Owicki–Gries proof system with auxiliary variables](owicki-gries-system-with-auxiliary-variables.md)
- [Hoare's disjoint-parallelism rule is incomplete without auxiliary variables](disjoint-parallel-rule-is-incomplete-without-aux.md)
- [Auxiliary variables are needed for shared-variable parallelism](auxiliary-variables-are-needed-for-shared-vars.md)
- [History instrumentation of parallel components](history-instrumentation.md)
- [Reachable states at component control points](reachable-state-annotations.md)
- [Initial states of reachability outlines](initial-states-of-reachability-outlines.md)
- [Local correctness of reachability outlines](local-correctness-of-reachability-outlines.md)
- [Interference freedom of reachability outlines](interference-freedom-of-reachability-outlines.md)
- [Final states of reachability outlines](final-states-of-reachability-outlines.md)
- [Relative completeness in the sense of Cook](cook-completeness.md)
- [Parallel programs over standard arithmetic](arithmetic-parallel-programs.md)
- [Owicki's calculus for arithmetic parallel programs](arithmetic-parallel-calculus.md)
- [Merging component histories in arithmetic parallel programs](merging-component-histories.md)
- [Relative completeness of Owicki's calculus over the natural numbers](arithmetic-relative-completeness.md)
- [Cook completeness for shared-variable parallel programs](cook-completeness-for-parallel-programs.md)
- [Semantic completeness of the Owicki–Gries system for parameterized programs](completeness-for-parameterized-parallel-programs.md)
- [The final adaptation premise fails for two shared assignments](old-premise-fails-for-shared-assignments.md)
