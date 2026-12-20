# Applying a bifunctor to two complexes — definition

Let $K,L$ be complexes in categories $C,D$ with zero morphisms, and let $F:C\times D\to E$ preserve zero arrows separately in the two inputs, with $E$ preadditive. Fix a total complex shape: it assigns a total degree and compatible differential signs to each bidegree. Assume total degrees have decidable equality and that the coproduct of $F(K_i,L_j)$ exists over the bidegrees $(i,j)$ of each total degree. Applying the bifunctor to $K,L$ gives the total complex of the bicomplex with those terms.

Source: Mathlib, [`HomologicalComplex.mapBifunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Bifunctor.lean#L125 "HomologicalComplex.mapBifunctor").
