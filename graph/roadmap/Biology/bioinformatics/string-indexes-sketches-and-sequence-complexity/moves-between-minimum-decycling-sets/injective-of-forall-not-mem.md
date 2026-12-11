# Walks that avoid a decycling set repeat no vertex

For a decycling set `M` of words
`Fin k → Fin σ` (`IsDecyclingSet M`) and a walk `v : Fin l → Fin k → Fin σ` of the de Bruijn graph
(`IsDeBruijnWalk v`) with `v i ∉ M` for every `i`, the map `v` is injective, so the walk is a path.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 5.2 (the graph left after removing `M` is a DAG).
