# Non Spec Projection

The non-speculative projection of a speculative trace keeps ordinary observations in order
except within segments from a start through the rollback with the same identifier. It removes
all transaction markers. A corrected target after a rollback is retained unless covered by
another rolled-back segment.

## Sources

- ATLAS roadmap, *Speculative semantics with prediction oracles*, citing [Guarnieri et al., *SPECTECTOR* (§IV, projections)](<https://www.microsoft.com/en-us/research/wp-content/uploads/2019/07/spectector.pdf>) (not read; unverified).
