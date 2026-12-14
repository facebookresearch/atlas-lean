# Information Gap eq sub

For a respondent of type `a`, the expected information score of answering `a` minus that of
answering `b` is
`∑ ω, P(ω | a) * (log P(ω | a) − log P(ω | b)) − ∑ t, P(t | a) * (log P(t | a) − log P(t | b))`,
where `P(ω | ·)` is `statePosterior` and `P(t | ·)` is `peerPosterior`.
