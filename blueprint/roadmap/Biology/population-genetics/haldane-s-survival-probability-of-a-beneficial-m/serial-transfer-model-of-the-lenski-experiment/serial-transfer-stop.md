# Serial Transfer Stop

The deterministic intraday stopping time `σ = log γ / r`: the time at which a Yule process
with reproduction rate `r`, started from `N` founders, reaches expected size `γ * N`. It does
not depend on `N`. At this time each founder's family size is geometric with parameter
`exp (-r * σ)` (Lemma A.3 of González Casanova, Kurt, Wakolbinger and Yuan 2016, arXiv:1505.01751
numbering), and `exp (-r * σ) = 1 / γ`.
