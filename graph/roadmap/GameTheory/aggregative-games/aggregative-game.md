# Aggregative game

An aggregative game has a finite set `I` of players, strategy sets
`S_i ⊆ ℝ^N` whose product `S` is compact, a set `T ⊆ ℝ^M` of parameters, an aggregator
`g(s) = H(∑_{i ∈ I} h_i(s_i))`, continuous on `S`, where `H : ℝ → ℝ` is strictly increasing and
the `h_i : ℝ^N → ℝ` are increasing, `x ≤ y` componentwise implying `h_i(x) ≤ h_i(y)`, and reduced
payoffs `Π_i : ℝ^N × ℝ × ℝ^M → ℝ`. Player `i`'s payoff `π_i(s, t) = Π_i(s_i, g(s), t)` is upper
semicontinuous on `S × T` and, for each `s_i ∈ S_i`, continuous in `(s_{-i}, t)` on `S_{-i} × T`.

## Sources

- introduced here, for the aggregative games of D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior 81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2, Definition 1 and the standing assumptions before it (p. 29), which call a game aggregative when its payoffs can be written so, with strictly increasing `h_i : ℝ → ℝ` and reduced payoffs on `S_i × X × T` for a set `X ⊆ ℝ` of aggregates, and which summarize an aggregative game by its reduced payoffs, strategy sets, aggregator and parameter, as here; its Section 5.4 (pp. 43–44) takes `h_i(q_i, a_i) = q_i` on strategies `(q_i, a_i) ∈ ℝ^2`, which is increasing but not strictly.
