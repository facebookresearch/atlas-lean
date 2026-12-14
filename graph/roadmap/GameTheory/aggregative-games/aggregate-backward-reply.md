# Aggregate backward reply correspondence

In an aggregative game with strategy sets `S_i`,
aggregator `g(s) = H(∑_j h_j(s_j))` and reduced payoffs `Π_i`, the aggregate backward reply to a
real `Q` given a parameter `t ∈ T` is the set `Z(Q, t) = {g(s) : s_i ∈ B_i(Q, t) for all i}`. Here
`B_i(Q, t) = {s_i ∈ S_i : s_i ∈ R̃_i(H⁻¹(Q) - h_i(s_i), t)}` is player `i`'s backward reply, where
`H⁻¹(Q)` is the real `z` with `H(z) = Q`, the set being empty if there is none, and `R̃_i(y, t)` is
empty unless `y = ∑_{j ≠ i} h_j(s_j)` for some `s_j ∈ S_j`, `j ≠ i`, and is then the set of the
strategies `x ∈ S_i` that maximize `Π_i(x, H(h_i(x) + y), t)` over `S_i`.

## Sources

- D. Acemoglu and M. K. Jensen, "Aggregate comparative statics", Games and Economic Behavior 81 (2013), 27–49 (read in the author's copy posted by the MIT Department of Economics), Section 2, (4) (p. 30), for the aggregates `Q ∈ X = g(S)`; here at every real `Q`.
