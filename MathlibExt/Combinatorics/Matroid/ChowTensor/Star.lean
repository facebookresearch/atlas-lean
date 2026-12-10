/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.ChowTensor

/-!
# Local Hodge–Riemann relations of tensor products of matroid Chow rings

Let `N` be a factor (a finite loopless matroid with nonempty ground set), `L` a list of factors and
`G` a nonempty proper flat of `N`. Following T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and
B. Wang, *A semi-small decomposition of the Chow ring of a matroid*, Adv. Math. 409 (2022),
arXiv:2002.03341, Section 2.6, and K. Adiprasito, J. Huh and E. Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), Proposition 7.15, the quotient of
`chowList (N :: L)` by the annihilator of the generator `y = x_G ⊗ 1`, with the degree map induced
by `y`, is the tensor product `chowList ((N ／ G) :: (N ↾ G) :: L)`. Hence the Hodge–Riemann
relations of the smaller tensor product give the local Hodge–Riemann relations of
`chowList (N :: L)` at `y`, and, by permutation invariance, at every generator; by AHK
Proposition 7.15 they give the hard Lefschetz property.

## Main definitions

* `ChowFactor.contract N G`, `ChowFactor.restrict N G`: the factors `N ／ G` and `N ↾ G`.
* `starGradedEquiv`: the isomorphism `A*(N) ⧸ ann x_G ≃ A*(N ／ G) ⊗ A*(N ↾ G)` induced by the
  pullback `φ^G`, of bundled graded algebras.
* `starQuotientGradedEquiv`: the isomorphism of bundled graded algebras
  `chowList (N :: L) ⧸ ann (x_G ⊗ 1) ≃ chowList ((N ／ G) :: (N ↾ G) :: L)`.

## Main results

* `ChowFactor.rank_eq_contract_add_restrict`, `dim_chowList_star`: dimension bookkeeping,
  `dim ((N ／ G) :: (N ↾ G) :: L) + 1 = dim (N :: L)`.
* `IsAmple.starQuotientGradedEquiv`: the image of an ample class is ample.
* `localHodgeRiemann_chowGen_inl`: the Hodge–Riemann relations for the ample classes of
  `chowList ((N ／ G) :: (N ↾ G) :: L)` give the local Hodge–Riemann relation of
  `chowList (N :: L)` at `x_G ⊗ 1` for every ample class.
* `exists_equiv_chowGen`: every generator of `chowList L` is moved to a first-slot generator by a
  graded isomorphism preserving ample classes.
* `ampleHardLefschetz_of_forall_dim_lt`: if every tensor product of smaller dimension satisfies the
  Hodge–Riemann relations for its ample classes, then `chowList L` satisfies the hard Lefschetz
  property for its ample classes.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Matroid.Chow

open TensorProduct MathlibExt.RingTheory.PoincareDuality
open scoped _root_.Matroid

universe u

variable {α : Type u}

namespace ChowFactor

/-- The factor given by the contraction `N ／ G` of a factor by a nonempty proper flat. -/
noncomputable abbrev contract (N : ChowFactor α) (G : ProperFlat N.matroid) : ChowFactor α :=
  ofNonempty (N.matroid ／ G.1) (G.sdiff_nonempty N.matroid)

/-- The factor given by the restriction `N ↾ G` of a factor to a nonempty proper flat. -/
noncomputable abbrev restrict (N : ChowFactor α) (G : ProperFlat N.matroid) : ChowFactor α :=
  ofNonempty (N.matroid ↾ G.1) G.2.2.1

/-- **Rank bookkeeping for a star.** For a nonempty proper flat `G` of `N`, the dimensions satisfy
`rank N = rank (N ／ G) + rank (N ↾ G) + 1`. -/
theorem rank_eq_contract_add_restrict (N : ChowFactor α) (G : ProperFlat N.matroid) :
    N.rank = (N.contract G).rank + (N.restrict G).rank + 1 := by
  have h := N.matroid.eRank_contract_add_eRk G.2.1.subset_ground
  have h1 : (N.matroid ／ G.1).eRank = ((N.contract G).rank : ℕ∞) + 1 := (N.contract G).eRank_eq
  have h2 : N.matroid.eRk G.1 = ((N.restrict G).rank : ℕ∞) + 1 := (N.restrict G).eRank_eq
  rw [h1, h2, N.eRank_eq] at h
  have h3 : (((N.contract G).rank + 1 + ((N.restrict G).rank + 1) : ℕ) : ℕ∞) =
      ((N.rank + 1 : ℕ) : ℕ∞) := by
    push_cast
    exact h
  have := Nat.cast_injective h3
  omega

end ChowFactor

/-- **Dimension bookkeeping for a star.**
`dim ((N ／ G) :: (N ↾ G) :: L) + 1 = dim (N :: L)`. -/
theorem dim_chowList_star (N : ChowFactor α) (L : List (ChowFactor α)) (G : ProperFlat N.matroid) :
    (chowList (N.contract G :: N.restrict G :: L)).dim + 1 = (chowList (N :: L)).dim := by
  change (N.contract G).rank + ((N.restrict G).rank + (chowList L).dim) + 1 =
    N.rank + (chowList L).dim
  rw [N.rank_eq_contract_add_restrict G]
  omega

section Star

variable (hPD : ChowPD α) (N : ChowFactor α) (L : List (ChowFactor α)) (G : ProperFlat N.matroid)
include hPD

/-- **The star of a flat, bundled.** Given Poincaré duality, the pullback `φ^G` induces an
isomorphism of bundled graded algebras between `A*(N) ⧸ ann x_G`, with the degree map induced by
`x_G`, and `A*(N ／ G) ⊗ A*(N ↾ G)`. -/
noncomputable def starGradedEquiv :
    GradedPDData.Equiv ((chowData N).quotient (x N.matroid G) 1)
      ((chowData (N.contract G)).tensor (chowData (N.restrict G))) :=
  GradedPDData.Equiv.quotientOfSurjective (isPD_chowData hPD N)
    ((isPD_chowData hPD (N.contract G)).tensor (isPD_chowData hPD (N.restrict G)))
    (x_mem_gradedPiece_one N.matroid G) (starPullback N.matroid G) starPullback_surjective
    (fun _ _ ha => starPullback_mem_tensorGrading ha) (starPushforward N.matroid G)
    starPushforward_starPullback
    (chowDegree_starPushforward N.eRank_eq (N.contract G).eRank_eq (N.restrict G).eRank_eq)
    (N.rank_eq_contract_add_restrict G)

/-- **The quotient by the annihilator of a first-slot generator.** The isomorphism of bundled
graded algebras between `chowList (N :: L) ⧸ ann (x_G ⊗ 1)`, graded by the images of the graded
pieces, of dimension `dim (N :: L) - 1`, with the degree map induced by `x_G ⊗ 1`, and
`chowList ((N ／ G) :: (N ↾ G) :: L)`; it sends the class of `a ⊗ b` to `φ^G(a) ⊗ b`
(reassociated). -/
noncomputable def starQuotientGradedEquiv :
    GradedPDData.Equiv ((chowList (N :: L)).quotient (chowGen (N :: L) (Sum.inl G)) 1)
      (chowList (N.contract G :: N.restrict G :: L)) :=
  ((GradedPDData.Equiv.quotientTmulOne (chowData N) (chowList L) (x N.matroid G) (d := 1)
    (by
      change 1 ≤ N.rank
      have := N.rank_eq_contract_add_restrict G
      omega)).trans
    (GradedPDData.Equiv.tensorCongr (starGradedEquiv hPD N G) (GradedPDData.Equiv.refl _))).trans
    (GradedPDData.Equiv.tensorAssoc _ _ _)

/-- The isomorphism `starQuotientGradedEquiv` sends the class of `a ⊗ b` to the reassociation of
`φ^G(a) ⊗ b`. -/
theorem starQuotientGradedEquiv_mk_tmul (a : ChowRing N.matroid) (b : (chowList L).carrier) :
    starQuotientGradedEquiv hPD N L G (Ideal.Quotient.mk _
        (a ⊗ₜ[ℝ] b : ChowRing N.matroid ⊗[ℝ] (chowList L).carrier)) =
      GradedPDData.Equiv.tensorAssoc (chowData (N.contract G)) (chowData (N.restrict G))
        (chowList L) (starPullback N.matroid G a ⊗ₜ[ℝ] b) := by
  rfl

/-- **Ample classes descend to the star.** The image under `starQuotientGradedEquiv` of the class
of an ample class of `chowList (N :: L)` is an ample class of
`chowList ((N ／ G) :: (N ↾ G) :: L)`. -/
theorem IsAmple.starQuotientGradedEquiv {ℓ : (chowList (N :: L)).carrier}
    (hℓ : IsAmple (N :: L) ℓ) :
    IsAmple (N.contract G :: N.restrict G :: L)
      (Chow.starQuotientGradedEquiv hPD N L G (Ideal.Quotient.mk _ ℓ)) := by
  classical
  obtain ⟨c, ℓ', hc, hℓ', rfl⟩ := hℓ.cons_inv
  obtain ⟨i, hi⟩ := G.2.2.1
  obtain ⟨j, hj⟩ := G.sdiff_nonempty N.matroid
  have hc₁ := hc.contract G.2.1.subset_ground hj
  have hc₂ := hc.restrict G.2.1.subset_ground hi
  convert IsAmple.cons (N := N.contract G) hc₁ (IsAmple.cons (N := N.restrict G) hc₂ hℓ')
    using 1
  rw [map_add, map_add, starQuotientGradedEquiv_mk_tmul, starQuotientGradedEquiv_mk_tmul,
    starPullback_ellClass c hi hj,
    show starPullback N.matroid G 1 = 1 from (starPullback N.matroid G).toRingHom.map_one,
    Algebra.TensorProduct.one_def, add_tmul, map_add,
    GradedPDData.Equiv.tensorAssoc_tmul, GradedPDData.Equiv.tensorAssoc_tmul,
    GradedPDData.Equiv.tensorAssoc_tmul]
  rw [show (1 : (chowList (N.restrict G :: L)).carrier) =
      ((1 : ChowRing (N.restrict G).matroid) ⊗ₜ[ℝ] (1 : (chowList L).carrier) :
        ChowRing (N.restrict G).matroid ⊗[ℝ] (chowList L).carrier) from rfl, tmul_add]
  abel

/-- **Local Hodge–Riemann at a first-slot generator from the star.** If
`chowList ((N ／ G) :: (N ↾ G) :: L)` satisfies the Hodge–Riemann relations for all its ample
classes, then for every ample class `ℓ` of `chowList (N :: L)` the local Hodge–Riemann relation
holds at the generator `x_G ⊗ 1`. -/
theorem localHodgeRiemann_chowGen_inl
    (hHR : AmpleHodgeRiemann (N.contract G :: N.restrict G :: L))
    {ℓ : (chowList (N :: L)).carrier} (hℓ : IsAmple (N :: L) ℓ) :
    GradedPDData.LocalHodgeRiemann (chowList (N :: L)) (chowGen (N :: L) (Sum.inl G)) ℓ :=
  GradedPDData.localHodgeRiemann_of_hodgeRiemann_quotient
    (((starQuotientGradedEquiv hPD N L G).hodgeRiemann_iff _).2
      (hHR _ (hℓ.starQuotientGradedEquiv hPD N L G)))

end Star

/-! ### Generators in any slot -/

/-- Tensoring with the identity of a first factor maps ample classes to ample classes along an
ample-preserving isomorphism. -/
theorem IsAmple.tensorCongr_refl {N : ChowFactor α} {L L' : List (ChowFactor α)}
    {e : GradedPDData.Equiv (chowList L) (chowList L')}
    (he : ∀ ℓ, IsAmple L ℓ → IsAmple L' (e ℓ)) {ℓ : (chowList (N :: L)).carrier}
    (hℓ : IsAmple (N :: L) ℓ) :
    IsAmple (N :: L')
      (GradedPDData.Equiv.tensorCongr (GradedPDData.Equiv.refl (chowData N)) e ℓ) := by
  obtain ⟨c, ℓ', hc, hℓ', rfl⟩ := hℓ.cons_inv
  convert IsAmple.cons hc (he ℓ' hℓ') using 1
  rw [map_add, GradedPDData.Equiv.tensorCongr_tmul, GradedPDData.Equiv.tensorCongr_tmul,
    ← GradedPDData.Equiv.coe_toAlgEquiv e 1, map_one]
  rfl

/-- **Moving a generator to the first slot.** For every generator `g` of `chowList L` there are a
factor `N`, a list `L'`, a nonempty proper flat `G` of `N` and an isomorphism of bundled graded
algebras `chowList L ≃ chowList (N :: L')` sending `g` to `x_G ⊗ 1` and ample classes to ample
classes. -/
theorem exists_equiv_chowGen : ∀ (L : List (ChowFactor α)) (g : ChowGen L),
    ∃ (N : ChowFactor α) (L' : List (ChowFactor α)) (G : ProperFlat N.matroid)
      (e : GradedPDData.Equiv (chowList L) (chowList (N :: L'))),
      e (chowGen L g) = chowGen (N :: L') (Sum.inl G) ∧ ∀ ℓ, IsAmple L ℓ → IsAmple (N :: L') (e ℓ)
  | [], g => PEmpty.elim g
  | N₀ :: L, Sum.inl G => ⟨N₀, L, G, GradedPDData.Equiv.refl _, rfl, fun _ h => h⟩
  | N₀ :: L, Sum.inr g => by
    obtain ⟨N, L₁, G, e₁, hg, he₁⟩ := exists_equiv_chowGen L g
    refine ⟨N, N₀ :: L₁, G, (GradedPDData.Equiv.tensorCongr (GradedPDData.Equiv.refl
      (chowData N₀)) e₁).trans (chowListSwapEquiv N₀ N L₁), ?_, fun ℓ h =>
        (IsAmple.tensorCongr_refl he₁ h).chowListSwap⟩
    rw [GradedPDData.Equiv.trans_apply, chowGen_cons_inr, GradedPDData.Equiv.tensorCongr_tmul, hg]
    exact chowListSwapEquiv_tmul N₀ N L₁ 1 (x N.matroid G) 1

/-- **Hard Lefschetz from the Hodge–Riemann relations in smaller dimension** (Adiprasito, Huh and
Katz, *Hodge theory for combinatorial geometries*, Ann. of Math. 188 (2018), Proposition 7.15,
with the stars of BHMPW, arXiv:2002.03341, Section 2.6). Given `ChowPD α`, if every tensor
product `chowList L'` of dimension smaller than that of `chowList L` satisfies the Hodge–Riemann
relations for all its ample classes, then `chowList L` satisfies the hard Lefschetz property for
all its ample classes. -/
theorem ampleHardLefschetz_of_forall_dim_lt (hPD : ChowPD α) (L : List (ChowFactor α))
    (ih : ∀ L' : List (ChowFactor α), (chowList L').dim < (chowList L).dim →
      AmpleHodgeRiemann L') :
    AmpleHardLefschetz L := by
  intro ℓ hℓ
  obtain ⟨c, hc, hℓeq⟩ := hℓ.exists_pos
  refine (isPD_chowList hPD L).hardLefschetz_of_localHodgeRiemann (chowGen_mem_grading_one L)
    (chowList_grading_succ_le_span L) hc hℓeq fun g => ?_
  obtain ⟨N, L', G, e, hg, he⟩ := exists_equiv_chowGen L g
  rw [e.localHodgeRiemann_iff, hg]
  intro q hq
  have hdim : (chowList (N.contract G :: N.restrict G :: L')).dim < (chowList L).dim := by
    have h1 := dim_chowList_star N L' G
    have h2 := e.dim_eq
    omega
  exact localHodgeRiemann_chowGen_inl hPD N L' G (ih _ hdim) (he ℓ hℓ) q hq

end MathlibExt.Combinatorics.Matroid.Chow
