# A Hilbert quotient is its orthogonal complement

For a closed subspace M of a real or complex Hilbert H, H/M with quotient norm is isometric to M_perp via x+M↦x−P_M x. In particular the quotient norm is Hilbertian.

## Proof sketch

Orthogonal decomposition makes the map well-defined and bijective. The projection remainder realizes the distance from x to M, which is the quotient norm. The transported inner product and completeness give the Hilbert quotient.

## Depends on

- [Hilbertian seminorms](hilbertian-seminorm.md)
- [Complete uniform space](../../../../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../../../hilbert-spaces/of-complete-space.md)
- [Orthogonal projections are contractions](../../../../../../hilbert-spaces/orthogonal-projections/orthogonal-projection-norm-bound.md)
- [Quotient seminorm equals distance to the subspace](../../../../hahn-banach-theorem/norm-mk-ql-apply.md)

## Sources

- Alexandre Grothendieck, Produits tensoriels topologiques et espaces nucléaires, Memoirs of the American Mathematical Society16 (1955), fourth printing1966 — [source edition](https://webusers.imj-prg.fr/~leila.schneps/grothendieckcircle/PTT.pdf), ChapterII §2.1, Lemma3 proof, p.38, quotient Hilbert spaces.
- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean), Submodule.starProjection_minimal and norm_starProjection_eq_infDist, lines227–256.
