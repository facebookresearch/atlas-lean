# Applying a bifunctor to two complexes

Let $K,L$ be complexes in categories $C,D$ with zero morphisms, and let $F:C\times D\to E$ preserve zero arrows separately in the two inputs, with $E$ preadditive. Fix a total complex shape: it assigns a total degree and compatible differential signs to each bidegree. Assume total degrees have decidable equality and that the coproduct of $F(K_i,L_j)$ exists over the bidegrees $(i,j)$ of each total degree. Applying the bifunctor to $K,L$ gives the total complex of the bicomplex with those terms.

## Idea

The two differentials change different inputs. Keeping them separate until totalisation makes their signs and effects on each summand visible.

## Statements

- [Applying a bifunctor to two complexes — definition](statement.md) (`HomologicalComplex.mapBifunctor`)

## In Mathlib

- [Compare the degree objects for two ways of associating three inputs (`HomologicalComplex.mapBifunctorAssociatorX`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/BifunctorAssociator.lean#L114 "HomologicalComplex.mapBifunctorAssociatorX")
- [Compare the total complexes after switching the two inputs (`HomologicalComplex.mapBifunctorFlipIso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/BifunctorFlip.lean#L48 "HomologicalComplex.mapBifunctorFlipIso")
- [Transport a homotopy in the first variable (`HomologicalComplex.mapBifunctorMapHomotopy₁`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/BifunctorHomotopy.lean#L177 "HomologicalComplex.mapBifunctorMapHomotopy₁")
- [Compare shifting the first input with shifting the output (`CochainComplex.mapBifunctorShift₁Iso`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/BifunctorShift.lean#L94 "CochainComplex.mapBifunctorShift₁Iso")
