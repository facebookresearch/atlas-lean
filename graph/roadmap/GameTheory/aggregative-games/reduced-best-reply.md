# Reduced best reply

In an aggregative game with strategy sets `S_i`, aggregator
`g(s) = H(∑_j h_j(s_j))` and reduced payoffs `Π_i`, player `i`'s reduced best reply to a real `y`
given a parameter `t ∈ T` is empty unless `y` is a value `∑_{j ≠ i} h_j(s_j)` of the others'
aggregate, with `s_j ∈ S_j` for `j ≠ i`; it is then the set `R̃_i(y, t)` of the strategies
`s_i ∈ S_i` that maximize `Π_i(s_i, H(h_i(s_i) + y), t)` over `S_i`.

## Sources

- D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior 81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2, (2) (p. 29), which defines the reduced best replies by `R_i(s_{-i}, t) = R̃_i(∑_{j ≠ i} h_j(s_j), t)`, `R_i(s_{-i}, t)` being player `i`'s best replies, at the values of the others' aggregate; here they are empty at other reals.
