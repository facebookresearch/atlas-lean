# Quantitative Hoare logic

Potential-valued assertions account for the time consumed by the deterministic while programs of the source, whose states map strings to integers. A finite prepotential guarantees termination, and the difference between the pre- and postpotential bounds the running time. The cost model charges one unit for skip, assignment and each guard evaluation.

For arbitrary potentials, a quantitative triple is derivable if and only if it is valid. The two directions are [Soundness of quantitative Hoare logic](quantitative-hoare-soundness.md) and [Completeness of quantitative Hoare logic](quantitative-hoare-completeness.md).

## Statements

- [Rules Closed](rules-closed.md)
- [Timed big-step semantics of IMP with integer states](least-rule-closed.md)
- [Timed big-step semantics of IMP with integer states](big-step-semantics-of-imp-with-execution-time.md)
- [Potentials over integer states](potential.md)
- [Lifting of a state predicate (Haslbeck and Nipkow, AFP `emb`)](lift-pred.md)
- [Lifting of a guard](lift-guard.md)
- [Closure under the six quantitative rules](rules-closed-2.md)
- [Quantitative Hoare logic for time bounds](logic.md)
- [Quantitative Hoare logic](quantitative-hoare-logic.md)
- [Soundness and completeness of quantitative Hoare logic](soundness-and-completeness-of-quantitative-hoare-logic.md)
- [Determinism of timed IMP execution](timed-execution-determinism.md)
- [Validity of sequential composition in quantitative Hoare logic](validity-of-sequential-composition.md)
- [Soundness of quantitative Hoare logic](quantitative-hoare-soundness.md)
- [Weakest prepotential of a timed IMP command](weakest-prepotential.md)
- [Quantitative validity as a bound on the weakest prepotential](validity-by-weakest-prepotential.md)
- [Equations for the weakest prepotential](weakest-prepotential-equations.md)
- [Derivability from the weakest prepotential](derivability-from-the-weakest-prepotential.md)
- [Completeness of quantitative Hoare logic](quantitative-hoare-completeness.md)
- [Verification conditions for quantitative Hoare logic](verification-conditions-for-quantitative-hoare-logic.md)
