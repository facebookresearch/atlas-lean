# Count Component

Add-one smoothing: `(c_x + 1) / (N + d)`, where `N = samples.length` and
`d = seenCounts.card + 1`. The unseen category has no simulated observations.
