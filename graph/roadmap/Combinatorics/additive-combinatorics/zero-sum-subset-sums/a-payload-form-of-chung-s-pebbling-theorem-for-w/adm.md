# Admissible predicates on a directed weighted cube

A predicate `Good v b` says that a
payload `b` may sit at the vertex `v`. It is admissible for the weights `[k₁, …, kₙ]` if, for every
coordinate `i` and every vertex `v` with `vᵢ = false`, any `kᵢ` payloads good at `v` have a payload
good at the vertex obtained by setting `vᵢ = true` that is at most the sum of the `kᵢ` payloads.
