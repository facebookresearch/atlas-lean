# State KL sub peer KL eq

Chain rule: for types `a` and `b`,
`∑ ω, P(ω | a) * log (P(ω | a) / P(ω | b)) − ∑ t, P(t | a) * log (P(t | a) / P(t | b)) =
∑ t, P(t | a) * ∑ ω, P(ω | a, t) * log (P(ω | a, t) / P(ω | b, t))`, where `P(ω | ·)` is
`statePosterior`, `P(t | ·)` is `peerPosterior` and `P(ω | ·, t)` is
`statePosteriorGivenPeer`.
