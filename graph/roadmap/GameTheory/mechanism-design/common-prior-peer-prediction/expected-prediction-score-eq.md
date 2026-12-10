# Expected Prediction Score eq

If `y k > 0` for every answer `k`, the expected prediction score of type `a` is
`∑ k, P(k | a) * log (y k) − ∑ ω, P(ω | a) * ∑ k, lik ω k * log (lik ω k)`, where
`P(k | a)` is `peerPosterior` and `P(ω | a)` is `statePosterior`; the second sum does not
depend on `y`.
