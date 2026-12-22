# Metric Graph Construction

Construction of the metric space `Point` of the core with its `presentation`
as the endpoint quotient of `G`, `compact` and `connected` witnesses, and finite
valence at every point (`valence_exists`). Its presentation vertices form a finite
nonempty model (`vertices_model`); every finite nonempty model containing all
non-valence-two points has a presentation on this same core (`model_exists`).
All presentations of this core have Betti number `G.betti` (`model_independent`),
and `euler_characteristic` gives the integer equality `G.betti = |E| - |V| + 1`.
For every finite leg count and attachment map, `legs` supplies a `LegRealization`
with its quotient, isometries, shortest-path metric, and noncompactness for a
positive leg count. For every finitely supported natural-valued weighting on each
such realization with support in the core, `weighted_total_genus` states that its
total genus, using this construction's core presentation, is `G.betti` plus its
finite genus sum. Consequently subdivision and legs do not change the Betti term.
