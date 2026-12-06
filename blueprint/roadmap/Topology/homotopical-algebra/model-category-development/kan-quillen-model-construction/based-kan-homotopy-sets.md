# Based homotopy sets of a Kan complex

For a Kan complex $X$, a vertex $v$, and $n\geq 0$, let $F_n(X,v)$ be the fibre over the constant boundary map at $v$ of $\operatorname{Map}(\Delta[n],X)\to\operatorname{Map}(\partial\Delta[n],X)$. The pointed set $\pi_n(X,v)$ is `SSet.π₀` of this fibre, based at the constant simplex. Equivalently, it consists of based simplices `SSet.PtSimplex X n v` modulo simplicial homotopy fixed on the boundary. Maps of based Kan complexes induce maps of these pointed sets.

## Construction

The internal-Hom fibration law makes $F_n(X,v)$ Kan. A vertex of the fibre is a pointed simplex; an edge is a cylinder map $\Delta[n]\times\Delta[1]\to X$ with the prescribed endpoints and constant boundary throughout. This is the instance of `SSet.RelativeMorphism.Homotopy` for the simplex boundary and the vertex subcomplex. Taking the quotient therefore gives `SSet.RelativeMorphism.HomotopyClass` for those same data. The boundary is empty at $n=0$, so this recovers the vertex components with the chosen component of $v$. A based map acts by postcomposition and preserves the distinguished class. The construction here only uses pointed sets.

## Depends on

- [Kan complex](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/kan-complex.md)
- [Connected components of a simplicial set](simplicial-connected-components.md)
- [Boundary and horn generators of the Kan–Quillen model](boundary-and-horn-model-generators.md)

## Proof depends on

- [The single-edge relation in a Kan complex is an equivalence relation](kan-vertex-homotopy-components.md)
- [Internal-Hom pullback maps preserve Kan fibrations](kan-internal-hom-pullback-fibration.md)

## Sources

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical Society, 1999, DOI 10.1090/surv/063 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Definition 3.4.4, p. 85, and Theorem 3.3.1, pp. 81–83.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [pointed simplices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/KanComplex/MulStruct.lean#L32-L49) and [relative homotopies and their quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/RelativeMorphism.lean#L82-L114).
