# Static analysis

- [One iteration of the simple work-list algorithm](step.md)
- [Monotone frameworks and the work-list algorithm](monotone-frameworks-and-the-worklist-algorithm.md)
- [Operation Costs](operation-costs.md)
- [Next State](next-state.md)
- [Next State step](next-state-step.md)
- [Iteration Cost](iteration-cost.md)
- [Costed Run](costed-run.md)
- [Reduces](reduces.md)
- [Running time of the simple work-list algorithm](running-time-of-the-simple-work-list-algorithm.md)
- [Live-variables analysis](live-variables-analysis.md)
- [Live variables in blocks that define before use](live-variables-in-blocks-that-define-before-use.md)
- [Classical dataflow analyses](classical-dataflow-analyses/README.md)
- [Interprocedural dataflow analysis](interprocedural-dataflow-analysis/README.md)
- [Inclusion- and unification-based pointer analysis](inclusion-and-unification-based-pointer-analysis/README.md)
- [Sound, optimal and complete abstractions](sound-optimal-and-complete-abstractions/README.md)
- [Soundness of Andersen's points-to analysis](andersen-points-to-soundness/README.md)
- [Constant propagation, constant folding and definite initialization](constant-propagation-constant-folding-and.md)
- [The meet-over-all-paths solution versus the fixed-point solution](meet-over-all-paths-versus-the-fixed-point.md)
- [Closure analysis (0-CFA) and the cubic algorithm](closure-analysis-0-cfa-and-the-cubic-algorithm.md)
- [Charge for one work-list iteration](step-charge.md)
- [Houdini inference of conjunctive loop invariants](houdini/README.md)
- [Convergence of widening and narrowing](widening-and-narrowing/README.md)
- [The result of reaching definitions analysis is the least solution](is-least-reaching-definitions.md)
- [Nothing reaches the entry](reaching-definitions-entry.md)
- [Gen and kill form of the constraints](constraint-eq-gen-union-diff-kill.md)
- [Every solution contains the reaching definitions](mem-of-reaches.md)
- [Reaching definitions analysis is a may analysis](mem-reaching-definitions-of-reaches.md)
- [The work-list algorithm computes reaching definitions](work-list-reaching-definitions.md)
- [Reaching definitions as the union over all paths](is-lub-path-values-reaching-definitions.md)

## Interval analysis with widening and narrowing

[Termination and soundness of interval analysis with widening and narrowing](widening-and-narrowing/interval-analysis-termination-and-soundness.md) covers finite boxes of integer intervals. Widening gives an initial bound on the collecting semantics; narrowing can improve it.

## Sources

- Background credit for interval analysis: A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/), Aarhus University lecture notes, 2022 (not read; unverified).
