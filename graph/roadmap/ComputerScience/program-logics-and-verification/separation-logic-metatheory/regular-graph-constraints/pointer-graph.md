# Graph

**Graph** (Kuncak and Rinard, SAS 2003, Definition 1). A graph
`G = ⟨V, s₁, s₂, null, root⟩` has a finite set `V` of nodes, two edge relations
`s₁, s₂ ⊆ V × V` (two pointer fields), and distinct constants `root, null ∈ V`. For each
`i ∈ {1, 2}`, `⟨null, x⟩ ∈ sᵢ` holds iff `x = null`.
