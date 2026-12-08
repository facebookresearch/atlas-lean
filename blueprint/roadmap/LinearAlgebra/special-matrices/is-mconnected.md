# M-connectivity of a two-layer network

A two-layer network `(A, B)` on the nodes `ι` is
*M-connected* if some graph of the following sequence is strongly connected. The graph `𝐆¹` has
the single nodes as hypernodes; given `𝐆ᵏ`, the graph `𝐆ᵏ⁺¹` has the strongly connected
components of `𝐆ᵏ` as hypernodes. In each graph a hypernode `J` links to a hypernode `I` when some
node `i ∈ I` has `A i j₁ > 0` and `B i j₂ > 0` for some `j₁, j₂ ∈ J`. Strong connectivity of the
intersection graph, with a link `j → i` when `A i j > 0` and `B i j > 0`, implies M-connectivity
(`isMConnected_of_intersection`), and M-connectivity implies the strong connectivity of both
layers (`IsMConnected.reflTransGen_left`, `IsMConnected.reflTransGen_right`).
