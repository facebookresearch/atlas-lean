# Prediction Gap eq

If `y k > 0` for every answer `k`, the expected prediction score of the peer posterior minus
that of `y` is `∑ k, P(k | a) * log (P(k | a) / y k)`. When `y` is also a probability vector this
is the divergence `D(P(peer | a) ‖ y)`; for an unnormalized `y` it need not be one, for example
`y = 2 • peerPosterior a` gives `−log 2`.
