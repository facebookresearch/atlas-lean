# Interim Score

The interim expected score of a respondent of type `a` who answers `b` and forecasts `y`,
when every other respondent of type `t` answers `r t` and forecasts `Y t`. In state `ω`, the
limiting frequency of type `t` is `lik ω t`; the limiting answer frequencies and average log
forecasts are computed from the others' strategy only, so the respondent's own report does not
affect them. The definition is total. It is the interim score of Eq. (2) when, in every state,
the others' answer frequencies are strictly positive and every type `t` forecasts a strictly
positive probability vector `Y t` (as for the truthful profile `(id, peerPosterior)` used below),
and `y` is a strictly positive probability vector, with `α ≥ 0`. Against the truthful profile with
`α > 0`, a forecast `y` in the simplex with a zero entry gets the boundary extension `⊥`
(`interimScore_truthful_eq_bot`). For other profiles and forecasts the value is not claimed to be
a BTS score.
