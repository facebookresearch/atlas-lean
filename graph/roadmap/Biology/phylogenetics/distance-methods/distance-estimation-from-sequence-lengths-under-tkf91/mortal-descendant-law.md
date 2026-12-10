# Mortal Descendant Law

Descendants of one mortal link, including itself if it survives, in the
linear birth–death process with birth rate `lam` and death rate `μ` per link.
For `0 < lam < μ` and `t ≥ 0`, the mass at zero is `μ * tkfBeta lam μ t`;
conditional on a positive count, the count is one plus a geometric random count
with success probability `1 - lam * tkfBeta lam μ t`. The interval projection
only totalizes the formula outside this parameter domain.
