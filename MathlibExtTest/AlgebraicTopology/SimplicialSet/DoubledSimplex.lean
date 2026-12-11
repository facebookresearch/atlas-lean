/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.DoubledSimplex
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Data.ZMod.Basic

open CategoryTheory Limits Simplicial Opposite HomologicalComplex SSet SSet.DoubledSimplex
open scoped Simplicial

noncomputable section

namespace DoubledSimplexTest

private abbrev R := AddCommGrpCat.of (ZMod 7)
private abbrev D (n : ℕ) := SSet.DoubledSimplex.obj.{0} n
private abbrev top (n : ℕ) := stdSimplex.objEquiv.{0}.symm (𝟙 ⦋n⦌)

-- Reversing the hemispheres takes +3 to -3, not +3, in the difference coordinate.
example : let e := topClassIso.{0} R 2
    (e.hom ≫ SSet.homologyMap (swap 3) R 3 ≫ e.inv) (3 : ZMod 7) = 4 := by
  intro e
  rw [homologyMap_swap, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg,
    Iso.hom_inv_id]
  decide

-- The two copies have identical edges but different oriented triangle generators.
-- Evaluate a cochain that counts the *lower* triangle on the actual normalized top cycle.
example : ∃ c : ((D 2).normalizedChainComplex R).X 2 ⟶ R,
    ((topCyclesIso R 1).hom ≫ ((D 2).normalizedChainComplex R).iCycles 2 ≫ c) (2 : ZMod 7) = 5 := by
  classical
  let u := (upper 2).app _ (top 2)
  let l := (lower 2).app _ (top 2)
  have h := top_simplices.{0} 2
  change u ≠ l ∧ (D 2).nonDegenerate 2 = {u,l} at h
  let c := ((D 2).isColimitCofanNormalizedChainComplex R 2).desc
    (Cofan.mk R fun z => if z.val = l then 𝟙 R else 0)
  have read (z : (D 2).nonDegenerate 2) : (D 2).ιNormalizedChainComplex z.val ≫ c =
      if z.val = l then 𝟙 R else 0 := ((D 2).isColimitCofanNormalizedChainComplex R 2).fac _ ⟨z⟩
  have hu := read ⟨u, h.2 ▸ Set.mem_insert _ _⟩
  have hl := read ⟨l, h.2 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  refine ⟨c, ?_⟩
  rw [topCyclesIso_hom_i_assoc, difference_eq, Preadditive.sub_comp]
  simp [h.1] at hu hl
  rw [hu, hl]; decide

-- Fold both top simplices onto just the lower copy. This is the identity on ordinary H₀
-- even though it kills top homology: the pushforward representative is a difference of
-- identical *ordinary* chains, not merely a normalized boundary.
example : let f := fold.{0} 2 ≫ lower 2
    SSet.homologyMap f R 0 = 𝟙 _ ∧ SSet.homologyMap f R 2 = 0 := by
  intro f
  constructor
  · let e := foldHomologyIso.{0} R (by decide : 0 ≠ 2)
    rw [show SSet.homologyMap f R 0 = e.hom ≫ e.inv by
      rw [foldHomologyIso_hom, foldHomologyIso_inv]; exact SSet.homologyMap_comp .., Iso.hom_inv_id]
  · obtain ⟨c, hc, hh⟩ := map_topClass R 1 f
    have e : (upper 2) ≫ f = (lower 2) ≫ f := by simp [f]
    have et := ConcreteCategory.congr_hom (NatTrans.congr_app e _) (top 2)
    change f.app _ ((upper _).app _ _) = f.app _ ((lower _).app _ _) at et
    rw [et, sub_self] at hc
    have hzero : c = 0 := (cancel_mono ((D 2).chainComplex R |>.iCycles 2)).mp (by simpa using hc)
    apply (cancel_epi (topClassIso R 1).hom).mp
    rw [hh, hzero, zero_comp, comp_zero]

-- A top simplex and its degeneracy are both real generators in the ordinary complex.
-- The degenerate one is killed by normalization, not equated in the underlying pushout.
example : let u := (upper 1).app _ (top 1)
    let l := (lower 1).app _ (top 1)
    (D 1).σ 0 u ≠ (D 1).σ 0 l ∧
      (D 1).ιChainComplex (R := R) ((D 1).σ 0 u) ≠ 0 ∧
      (D 1).ιNormalizedChainComplex (R := R) ((D 1).σ 0 u) = 0 := by
  intro u l
  constructor
  · intro h
    apply (top_simplices 1).1
    have e := congrArg ((D 1).δ (0 : Fin 2).castSucc) h
    simpa only [SSet.δ_comp_σ_self_apply] using e
  · constructor
    · intro h
      let a := Sigma.desc (fun _ : (D 1) _⦋2⦌ => 𝟙 R)
      have e : (𝟙 R : R ⟶ R) = 0 := calc
        _ = (D 1).ιChainComplex ((D 1).σ 0 u) ≫ a := by
          simp [a, SSet.ιChainComplex]
        _ = 0 := by rw [h, zero_comp]
      exact (by decide : (1 : ZMod 7) ≠ 0) (ConcreteCategory.congr_hom e 1)
    · apply (D 1).ιNormalizedChainComplex_eq_zero
      rw [SSet.degenerate_eq_iUnion_range_σ]
      exact Set.mem_iUnion.mpr ⟨0, u, rfl⟩

-- Off the diagonal this is ordinary, not reduced, homology; the empty boundary of a
-- zero-simplex leaves two independent summands, whereas a doubled triangle has no H₁.
example : Nonempty ((D 0).homology R 0 ≅ R ⊞ R) ∧ IsZero ((D 2).homology R 1) := by
  let : HasBinaryBiproducts (ChainComplex AddCommGrpCat.{0} ℕ) :=
    HasBinaryBiproducts.of_hasBinaryProducts
  exact ⟨⟨zeroDoubleHomologyIso R⟩, (remainingHomology R 1).2 0 (by decide)⟩

end DoubledSimplexTest
