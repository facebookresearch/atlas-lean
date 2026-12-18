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
- [Classical dataflow analyses](classical-dataflow-analyses/README.md)
- [Interprocedural dataflow analysis](interprocedural-dataflow-analysis/README.md)
- [Inclusion- and unification-based pointer analysis](inclusion-and-unification-based-pointer-analysis/README.md)
- [Sound, optimal and complete abstractions](sound-optimal-and-complete-abstractions/README.md)
- [Soundness of Andersen's pointer analysis](soundness-of-andersen-s-pointer-analysis.md)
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

Interval analysis bounds each integer variable separately. See [Interval abstract domain and Galois insertion](../abstract-interpretation/numerical-abstract-domains/interval-abstract-domain-and-galois-connection.md) for the order by inclusion and the empty interval. Standard widening is the empty-threshold case of [Threshold widening operator on intervals](../abstract-interpretation/widening-narrowing-and-policy-iteration/threshold-widening-operator.md). It keeps an old bound unless the new interval extends past it, in which case that bound moves to infinity. The empty interval is neutral. See [Termination and precision of threshold widening](../abstract-interpretation/widening-narrowing-and-policy-iteration/termination-and-precision-of-threshold-widening.md) for stabilization on arbitrary inputs in finite dimensions.

- [Widening for arbitrary input sequences](arbitrary-input-widening.md)
- [Unguarded widening reaches a pre-fixed point](unguarded-widening.md)
- [Narrowing on ordered pairs of bounds](narrowing-on-ordered-pairs.md)
- [Narrowing on nested integer intervals](interval-narrowing.md)
- [Interval narrowing precludes an infinite strict descent](interval-narrowing-descent.md)
- [Narrowing from a pre-fixed point of a monotone map](narrowing-from-a-prefixed-point.md)

For the iteration on abstract states, assume a finite set $V$ of variables. A nonempty box assigns a nonempty integer interval to each variable. Order these boxes by componentwise inclusion and represent the empty box by a single least element $\bot_V$. A box with any empty component is $\bot_V$. If $V$ is empty, the empty assignment is distinct from $\bot_V$.

For nested boxes $B\le A$, assume that $A\mathbin{\Delta}B=\bot_V$ if $B=\bot_V$. Otherwise narrow $A(v)$ with $B(v)$ at each $v\in V$. Only infinite endpoints can change in a nonempty result. For a monotone map $F$ on this box lattice, narrowing from the unguarded widening result stabilizes. The widening result and each narrowing iterate $X$ satisfy $F(X)\le X$. This termination statement does not cover infinitely many variables.

For the connection with collecting semantics, see [Concretization-only soundness of abstract interpretation](../abstract-interpretation/foundations-and-reduced-products/concretization-only-abstract-interpretation-soundness.md). Let the collecting semantics be the least fixed point of a monotone concrete map $G$ on a complete lattice. If concretization $\gamma$ is monotone and $G(\gamma(X))\le\gamma(F(X))$ for every abstract state $X$, then the concretization of each such pre-fixed point bounds the collecting semantics from above.

## Sources

- P. Cousot and R. Cousot, [*Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf), POPL 1977, §7, pp. 243–244, and §§9.1–9.4, pp. 245–249, for integer bounds and the two approximation phases.
- P. Cousot and R. Cousot, [*Comparing the Galois Connection and Widening/Narrowing Approaches to Abstract Interpretation*](https://cs.nyu.edu/~pcousot/publications.www/CousotCousot-PLILP-92-LNCS-n631-p269--295-1992.pdf), PLILP 1992, Examples 5 and 11, (3), (13) and (14), for the order and endpoint rules, including empty arguments.
- G. Gange, J. A. Navas, P. Schachte, H. Søndergaard and P. J. Stuckey, [*Dissecting Widening: Separating Termination from Information*](https://jorgenavas.github.io/papers/isolated-widening-APLAS19.pdf), APLAS 2019, §§1–2, pp. 2–6 of the authors' copy, for the per-variable intervals, transfer condition (2), arbitrary inputs (3) and iteration (5).
- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, authors' revision of 21 January 2026, §§13.9.1–2, pp. 272 and 275, for pointwise lifting to states and narrowing with bottom, and §13.9.5, pp. 277–278, for termination on finite tuples and the separate bottom case.
- Background credit for interval analysis: A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/), Aarhus University lecture notes, 2022 (not read; unverified).
