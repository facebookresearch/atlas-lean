/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.FinitePunctures
import Mathlib.Data.ZMod.Basic

/-! # Local homology coordinates at distinct marked points -/

open CategoryTheory Limits AlgebraicTopology Set

-- The inclusion of the false summand into homology relative to both punctures becomes an
-- isomorphism at false, but its composite with restriction at true is zero.
example :
    let X := TopCat.of Bool
    let S := (univ : Set X)
    let i : S := ⟨false, trivial⟩
    let j : S := ⟨true, trivial⟩
    let U : Set X := {false}
    let F := relativeSingularHomologyFunctor AddCommGrpCat.{0} (AddCommGrpCat.of (ZMod 5)) 0
    let k := F.map (excisionTopPairHom X Sᶜ U)
    IsIso (k ≫ F.map (forgetOtherPunctures S i)) ∧ k ≫ F.map (forgetOtherPunctures S j) = 0 := by
  intro X S i j U F k
  have : T2Space X := inferInstanceAs (T2Space Bool)
  have : Finite S := inferInstanceAs (Finite ↥(univ : Set Bool))
  have ho : IsOpen U := isOpen_discrete _
  have hx : i.val ∈ U := rfl
  have hU (x : S) (h : x.val ∈ U) : x = i := Subtype.ext h
  let G := AddCommGrpCat.of (ZMod 5)
  let L := fun x : S => F.obj (TopPair.ofSubset ({x.val}ᶜ : Set X))
  let e := isolatingPunctureIso S U i ho hx hU G 0
  constructor
  · have he : e.hom = k ≫ F.map (forgetOtherPunctures S i) :=
      isolatingPunctureIso_hom S U i ho hx hU G 0
    rw [← he]
    exact e.isIso_hom
  · have w : e.hom ≫ biproduct.ι L i = k ≫ (finitePunctureIso S G 0).hom :=
      isolatingPunctureIso_hom_ι S U i ho hx hU G 0
    have hij : i ≠ j := fun h => Bool.false_ne_true (congrArg Subtype.val h)
    have h := congrArg (fun m => m ≫ biproduct.π L j) w
    have hp : (finitePunctureIso S G 0).hom ≫ biproduct.π L j =
        F.map (forgetOtherPunctures S j) := finitePunctureIso_hom_π S G 0 j
    erw [Category.assoc e.hom, biproduct.ι_π_ne L hij, comp_zero, Category.assoc k, hp] at h
    exact h.symm

-- Infinitely many disjoint open neighborhoods are allowed by the excision comparison. The
-- summand indexed by k is included by the actual inclusion of its singleton neighborhood.
example (k : ℕ) (n : ℕ) :
    let X := TopCat.of ℕ
    let A := (∅ : Set X)
    let U := fun i : ℕ => ({i} : Set X)
    let R := AddCommGrpCat.of ℤ
    let F := relativeSingularHomologyFunctor AddCommGrpCat.{0} R n
    ∃ e : (∐ fun i => F.obj (excisionSourcePair X A (U i))) ≅ F.obj (TopPair.ofSubset A),
      Sigma.ι _ k ≫ e.hom = F.map (excisionTopPairHom X A (U k)) := by
  intro X A U R F
  have hA : IsOpen A := isOpen_empty
  have ho (i : ℕ) : IsOpen (U i) := isOpen_discrete _
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := fun i j h => Set.disjoint_singleton.mpr h
  have hc : Aᶜ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr ⟨x, rfl⟩
  exact ⟨disjointOpenExcisionIso A U hA ho hd hc R n, disjointOpenExcisionIso_ι _ _ _ _ _ _ _ _ _⟩
