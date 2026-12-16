# Log peer Posterior sub

Logarithmic form of Bayes reciprocity: for types `a`, `b` and `t`,
`log P(peer = a | t) − log P(peer = b | t) =
(log P(peer = t | a) − log P(peer = t | b)) + (log P(a) − log P(b))`, where `P(peer = · | ·)`
is `peerPosterior` and `P(·)` is `signalProb`.
