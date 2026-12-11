/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskAttachment
public import MathlibExt.AlgebraicTopology.ProjectiveSpace.CellAttachment
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology

/-!
# Singular homology of a complex projective space relative to its hyperplane

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Example 0.6, pp. 6–7, §2.2, Lemma 2.34(a), pp. 137–138,
  and pp. 140–141, 153 (cellular homology and coefficients). Page numbers are printed pages.
-/

public noncomputable section

open CategoryTheory Limits ZeroObject Topology Metric AlgebraicTopology DiskAttachment
open scoped LinearAlgebra.Projectivization

namespace Projectivization.HyperplaneHomology

local notation "lines(" n ")" => TopCat.of (ℙ ℂ (Fin n → ℂ))
local notation "step(" n ")" => TopCat.ofHom (CellAttachment.skeletonInclusion n)

private abbrev data (n : ℕ) := CellAttachment.exists_isPushout_diskBoundaryInclusion n

private lemma embedding (n : ℕ) : IsEmbedding (step(n)) := by
  let sq := (data n).choose_spec.choose_spec
  have : CompactSpace lines(n) := inferInstanceAs (CompactSpace (ℙ ℂ (Fin n → ℂ)))
  have : T2Space lines(n + 1) := inferInstanceAs (T2Space (ℙ ℂ (Fin (n + 1) → ℂ)))
  exact ((CellAttachment.skeletonInclusion n).continuous.isClosedEmbedding
    (Types.pushoutCocone_inr_injective_of_isColimit (sq.flip.map (forget TopCat)).isColimit
      (boundaryEmbedding (2 * n)).injective)).isEmbedding

/-- **The successive projective hyperplane pair.**
For $n\ge0$, take the space of complex lines in $n+1$ coordinates relative to the embedded
space of lines in the first $n$. The embedding appends a final zero. At $n=0$ the pair
is a point relative to the empty set, not a pointed quotient space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7. The empty stage is included here. -/
@[expose] def pair (n : ℕ) : TopPair.{0} := TopPair.of step(n) (by exact embedding n)

/-- **Relative homology of consecutive finite complex projective spaces.**
For the standard hyperplane of complex projective $n$-space and any abelian group $G$,
relative singular homology in degree $k\ge0$ is isomorphic to $G$ if $k=2n$ and is zero
otherwise. At $n=0$ this is the homology of a point relative to the empty set. The
isomorphism does not choose the sign of a complex orientation.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 0.6, pp. 6–7, for the filtration, §2.2, Lemma 2.34(a),
pp. 137–138, and p. 153, for successive skeleta with abelian coefficients. The stated
coordinate on the actual relative singular groups is constructed here. -/
def relativeIso (n k : ℕ) (G : AddCommGrpCat.{0}) :
    (relativeSingularHomologyFunctor _ G k).obj (pair n) ≅ if k = 2 * n then G else 0 := by
  cases n with
  | zero =>
    let P := pair 0
    have : IsEmpty P.snd := ⟨fun x => x.rep_ne_zero (Subsingleton.elim ..)⟩
    have hp (x : ℙ ℂ (Fin 1 → ℂ)) : x.submodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_submodule]; simp)
    have : Subsingleton P.fst := ⟨fun x y => submodule_injective ((hp x).trans (hp y).symm)⟩
    have : Nonempty P.fst := ⟨mk ℂ (fun _ : Fin 1 => 1) (fun h => one_ne_zero (congrFun h 0))⟩
    refine (singularHomologyEmptyPairObjIso _ G P k).symm ≪≫ ?_
    cases k with
    | zero => exact singularHomologyZeroIso_of_contractible _ G P.fst
    | succ k =>
      exact (isZero_singularHomology_of_contractible _ G _ (Nat.succ_ne_zero k) P.fst).isoZero
  | succ n =>
    let sq := (data (n + 1)).choose_spec.choose_spec
    let m := 2 * n + 1
    have e : 2 * (n + 1) = m + 1 := by dsimp [m]; omega
    let es : TopCat.diskBoundary.{0} (2 * (n + 1)) ≅ TopCat.sphere.{0} m :=
      eqToIso (congrArg TopCat.diskBoundary e)
    cases k with
    | zero =>
      rw [ite_eq_right (by omega : 0 ≠ 2 * (n + 1))]
      let P := pair (n + 1)
      have : PathConnectedSpace P.fst :=
        inferInstanceAs (PathConnectedSpace (ℙ ℂ (Fin (n + 2) → ℂ)))
      have hne : Nonempty P.snd := ⟨mk ℂ (fun _ : Fin (n + 1) => 1)
        (fun h => one_ne_zero (congrFun h 0))⟩
      exact (isZero_relativeSingularHomologyZero_of_pathConnectedSpace _ G P hne).isoZero
    | succ k =>
      refine sphereBoundaryIso sq (embedding _) G k ≪≫
        (reducedSingularHomologyFunctor _ G k).mapIso es ≪≫ ?_
      by_cases h : k = m
      · subst k; rw [ite_eq_left e.symm]; exact reducedSphereHomologyIso G m
      · rw [ite_eq_right (by omega : k + 1 ≠ 2 * (n + 1))]
        exact (isZero_reducedSphereHomology_of_ne G m k h).isoZero

end Projectivization.HyperplaneHomology
