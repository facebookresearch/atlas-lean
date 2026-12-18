# Game with strategic substitutes

A game with strategy sets `S_i ⊆ ℝ^N`, a set `T ⊆ ℝ^M`
of parameters and payoffs `π_i(s_i, s_{-i}, t)`, `ℝ^N` being ordered componentwise, has strategic
substitutes if each `S_i` is a lattice, containing the componentwise maximum `s_i ∨ s_i'` and
minimum `s_i ∧ s_i'` of any two of its points, and, for each player `i` and parameter `t ∈ T`,
the payoff `π_i` is supermodular in `s_i`, the difference
`π_i(s_i ∨ s_i', s_{-i}, t) - π_i(s_i, s_{-i}, t)` being at least
`π_i(s_i', s_{-i}, t) - π_i(s_i ∧ s_i', s_{-i}, t)` for all `s_i, s_i' ∈ S_i` and
`s_{-i} ∈ S_{-i}`, and has decreasing differences in `s_i` and `s_{-i}`: for `s_i > s_i'` in `S_i`,
the difference `π_i(s_i, s_{-i}, t) - π_i(s_i', s_{-i}, t)` is nonincreasing in `s_{-i} ∈ S_{-i}`,
ordered componentwise.

## Sources

- introduced here, for the games with strategic substitutes of D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior 81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 3, Definition 3 and the paragraph after it (p. 30), which are stated there for finitely many players.
