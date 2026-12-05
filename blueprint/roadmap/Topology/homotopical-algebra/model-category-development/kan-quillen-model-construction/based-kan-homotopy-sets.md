# Based homotopy sets of a Kan complex

For a Kan complex X, a vertex v and n≥0, let Fₙ(X,v) be the fibre over the constant boundary map at v of Map(Δ[n],X)→Map(∂Δ[n],X). Define πₙ(X,v)=π₀Fₙ(X,v), based at the constant n-simplex. Its representatives are n-simplices with every face at v, modulo simplicial homotopy fixed on the boundary. Maps of based Kan complexes induce maps of these pointed sets.

## Construction

The internal-Hom pullback fibration law makes Fₙ(X,v) Kan, so the preceding vertex equivalence relation applies. An edge of this mapping fibre is exactly a map Δ[n]×Δ[1]→X with the prescribed constant boundary and endpoints. Precomposition in the simplex coordinate gives the mapping simplicial set, and a based map X→Y preserves the fibre and its distinguished vertex. These are pointed sets at this stage; their group structures for n≥1 come from the later realization comparison.

## Depends on

- [Boundary and horn generators of the Kan–Quillen model](boundary-and-horn-model-generators.md)
- [Vertex homotopy components of a Kan complex](kan-vertex-homotopy-components.md)

## Proof depends on

- [Internal-Hom pullback maps preserve Kan fibrations](kan-internal-hom-pullback-fibration.md)

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definition3.4.4, p85; Theorem3.3.1, pp81–83. The source expressly postpones group laws until Proposition3.6.3.
