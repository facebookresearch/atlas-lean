# Strong NP-hardness of copy-number profile transformation, unary form

For every fixed
deletion-permissive unit-cost function, deciding whether the minimum transformation cost is at
most the given budget is NP-hard with all numerical inputs encoded in unary, for each choice of
restricting both input profiles to positive entries and restricting all events to deletions. The
profiles are nonempty and have equal dimensions, and the cost function is a parameter, not
encoded input. This is the unary-encoding counterpart of
`boundedTransformationDec_stronglyNPHard` in
`WantedExt.Biology.CancerGenomics.CopyNumberProfileTransformationWanted`, which states the
binary-encoded problem restricted to polynomially bounded copy numbers.

## Sources

- G. Cordonnier and M. Lafond, "Comparing copy-number profiles under multi-copy amplifications and deletions", BMC Genomics 21(Suppl 2):198 (2020), Theorem 1. https://doi.org/10.1186/s12864-020-6611-3
