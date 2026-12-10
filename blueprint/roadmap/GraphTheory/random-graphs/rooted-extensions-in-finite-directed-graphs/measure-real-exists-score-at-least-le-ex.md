# From a scalar large-tail estimate to a global graph score

At each position `u i`,
fix an exact core state `c i`; test all outside vertices against the *pointed* pattern `(H,q)`,
so that site `i` accepts the profiles `rootedProfiles (c i) H q`. The statement writes out
the mean `l i = ∑ⱼ (ρ i j).real (rootedProfiles (c i) H q)` of accepted outside vertices.
The event is existence of an occurring site whose count satisfies `ScoreAtLeast` at score `s`
(the finite maximum event, false when no site qualifies). Its probability is at most
`expectedCount μ A * exp (-s)`, where `A i = {ω | (readSite (u i) (G ω)).1 = c i}`. The
hypotheses about the graph are laws of raw edge blocks, not independence of the resulting tests
across positions.

Only the scalar large-excess inequality `hlarge` is a premise: it is a finite numerical check on
the attainable counts `n ≤ m` at each site with positive mean and relative excess above
`switchPoint`. The Chernoff branch, the exact-core probability and the union factor do not need
that estimate. One may refine each position into its compatible exact core states: they are
disjoint there and their weights add, without mixing their Bernoulli laws.
