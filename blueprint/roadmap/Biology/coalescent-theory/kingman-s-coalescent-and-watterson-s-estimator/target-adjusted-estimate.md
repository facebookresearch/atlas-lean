# Target Adjusted Estimate

Derived method-of-moments estimate allowing unequal target sizes. If both target sizes
`lRef`, `lNew` and the reference count `sRef` are positive, return
`some (refRate * ((sNew / lNew) / (sRef / lRef)))`. A zero new-class count then gives `some 0`.
If either target size or the reference count is zero, return `none`.
