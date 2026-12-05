# Serial Transfer Stop

The deterministic intraday stopping time `σ = log γ / r`: the time at which a Yule process
with reproduction rate `r`, started from `N` founders, reaches expected size `γ * N`. It does
not depend on `N`. At this time each founder's family size is geometric with parameter
`exp (-r * σ)` (the source's Lemma A.3), and `exp (-r * σ) = 1 / γ`.
