# Smooth compact cutoffs in Euclidean open sets

For compact C contained in an open U⊆R^d, there is smooth chi:R^d→[0,1] with compact support contained in U and chi=1 on a neighborhood of C.

## Proof sketch

Cover C by finitely many small Euclidean balls whose larger closures lie in U. Smooth radial bumps on these pairs exist; combine them by chi=1−product_j(1−chi_j). The finite union of larger closed balls is compact and the product gives the required plateau.

## Depends on

- [The compact-derivative topology on smooth functions](smooth-function-space.md)

## Proof depends on

- [Smooth radial bumps in Euclidean space](euclidean-smooth-radial-bump.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/BumpFunction/Basic.lean), smooth bump construction and plateau/support lemmas.
- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society16 (1955), fourth printing1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), ChapterII §2.3,Theorem10 proof,p.55, multiplication by compact cutoffs.
