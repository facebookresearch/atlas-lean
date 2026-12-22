# Total Genus

For a presentation `R : CorePresentation G X` of this weighted graph's own
compact core, `totalGenus W R = G.betti + W.genus.sum (fun _ k => k)` where
`G.betti = (G.edgeCount + 1) - G.vertexCount`, the first Betti number $|E| - |V| + 1$ of the
connected graph `G`, with $E$ and $V$ its sets of edges and vertices.
The finite support is contained in the isometrically embedded core, so the sum is
exactly the sum of the genus weights over the core. The Betti term is computed
from this core presentation's bounded edges and vertices; legs contribute neither
to that term nor to the weight sum.
