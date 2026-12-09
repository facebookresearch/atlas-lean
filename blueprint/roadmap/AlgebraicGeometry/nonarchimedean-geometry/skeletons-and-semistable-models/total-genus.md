# Total Genus

For a presentation `R : CorePresentation G X` of this weighted graph's own
compact core, `totalGenus W R = G.betti + W.genus.sum (fun _ k => k)`.
The finite support is contained in the isometrically embedded core, so the sum is
exactly the sum of the genus weights over the core. The Betti term is computed
from this core presentation's bounded edges and vertices; legs contribute neither
to that term nor to the weight sum.
