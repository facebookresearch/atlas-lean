# Imbalance of a node of a bidirected graph

**Imbalance of a node of a bidirected graph** (Schmidt and Alanko, *Algorithms Mol. Biol.* 18
(2023), 5, Preliminaries). Count the incidences `v^d` in the arcs, a self-loop with that
incidence counting twice: this is `EndpointMapMultigraph.degreeWithin G.fst G.snd univ (v, d)`.
A normal node `v` has outdegree `δ⁺(v)`, its number of incidences `v⊕`, indegree `δ⁻(v)`, its
number of incidences `v⊖`, and imbalance `δ⁺(v) - δ⁻(v)`; a self-complemental node `v` has degree
`δ(v)`, its number of incidences `v⊙`, and imbalance `1` if `δ(v)` is odd and `0` otherwise.
