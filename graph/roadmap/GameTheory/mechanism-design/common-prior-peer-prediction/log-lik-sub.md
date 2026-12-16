# Log lik sub

Logarithmic form of Bayes' rule: for types `a`, `b` and a state `ω`,
`log (lik ω a) − log (lik ω b) =
(log P(ω | a) − log P(ω | b)) + (log P(a) − log P(b))`, where `P(ω | ·)` is `statePosterior`
and `P(·)` is `signalProb`.
