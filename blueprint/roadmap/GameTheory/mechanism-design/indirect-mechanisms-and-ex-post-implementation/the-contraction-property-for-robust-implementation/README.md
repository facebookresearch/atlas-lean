# The contraction property for robust implementation

In environments where each agent's preferences depend on the type profile through a monotone aggregator with strict single crossing, robust implementation, in which iterated deletion of never-best responses under arbitrary beliefs leaves only the intended outcome, is tied to a contraction property: for every profile of possible misreports, some agent's own misreport moves his aggregator in its own direction whatever the others report. With linear aggregators the contraction property is a spectral condition on the matrix of interdependence weights.

## Idea

A misreport survives only if some belief about the others' misreports justifies it. When one agent's own type dominates his aggregator, his largest misreport is never justified, and the sets of surviving misreports shrink. With linear aggregators the size of the surviving misreports is a nonnegative vector, and shrinking for some agent at every stage is the statement that the interdependence matrix has no nonnegative vector it fails to contract.

## Statements

- [The contraction property holds exactly when the interdependence matrix has spectral radius below one](the-contraction-property-holds-exactly-when-the-interdependence-matrix-has-spectral-radius-below-one.md)
- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)
- [Robust implementation by iterated deletion of never-best responses](robust-implementation-by-iterated-deletion-of-never-best-responses.md)
- [Strict ex post incentive compatibility and the contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md)
- [Strict ex post incentive compatibility and contraction give robust implementation in the direct mechanism](strict-ex-post-incentive-compatibility-and-contraction-give-robust-implementation-in-the-direct-mechanism.md)
- [The contraction property for linear aggregators](the-contraction-property-for-linear-aggregators.md)
- [Contraction in symmetric, common-interest and cyclic models](contraction-in-symmetric-common-interest-and-cyclic-models.md)

## Related topics

- [Robust implementation equals ex post implementation in separable environments](../robust-mechanism-design-and-ex-post-equivalence/robust-implementation-equals-ex-post-implementation-in-separable-environments.md): partial implementation on all type spaces and ex post incentive compatibility.
- [Only trivial choice functions are generically ex post implementable](../generic-impossibility-of-ex-post-implementation/only-trivial-choice-functions-are-generically-ex-post-implementable.md): multidimensional signals.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Sections 2, 4–6 and Appendix A.
