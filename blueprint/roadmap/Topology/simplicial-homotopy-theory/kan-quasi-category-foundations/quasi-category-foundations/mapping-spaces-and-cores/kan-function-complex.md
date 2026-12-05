# Function complexes with Kan target are Kan

For simplicial sets A,X in a universe u, if X is a Kan complex then the internal hom X^A is a Kan complex. The source A is arbitrary; it is not assumed Kan.

## Proof sketch

Apply the fibration property of internal hom to the fibration X→*. The internal hom of the terminal simplicial set is terminal, so the induced terminal map of X^A is a fibration.

## Sources

- Mathlib, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean), SSet.instKanComplexObjIhom, final instance of the module; the full compiled proof signature and the internal-hom fibration route are checked.
