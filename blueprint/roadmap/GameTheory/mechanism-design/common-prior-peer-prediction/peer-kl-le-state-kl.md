# Peer KL le state KL

Data processing through the common likelihood channel: for types `a` and `b`,
`∑ t, P(t | a) * log (P(t | a) / P(t | b)) ≤ ∑ ω, P(ω | a) * log (P(ω | a) / P(ω | b))`, where
`P(t | ·)` is `peerPosterior` and `P(ω | ·)` is `statePosterior`.
