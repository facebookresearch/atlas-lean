/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.MachineLearning.PACLearning.VersionSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Radon

/-!
# Dual Helly number of a concept class

For a concept class `H`, the version space `setVersionSpace` over a set of
labelled examples, the dual Helly number `dualHellyNumber` (the least bound on
inconsistent subsets), hollow stars `IsHollowStar` and their supremum
`hollowStarNumber`, the combinatorial closedness predicate `IsHellyClosed`,
and the class `halfspaces` of affine halfspaces in `ℝⁿ`.

The main result `hollowStarNumber_le_dualHellyNumber` shows the hollow star
number is at most the dual Helly number, with equality for finite dual Helly
number or closed classes; that singletons on `ℕ` have hollow star number `2`
and infinite dual Helly number; and that halfspaces in `ℝⁿ` have hollow star
number `n + 2`. The inequality holds because a hollow star's range is
inconsistent and each of its inconsistent subsets has the star's full length;
the equalities list a minimal inconsistent set as a hollow star; the halfspace
upper bound uses Helly's theorem in parameter space, and the lower bound an
explicit vertex set.

O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

/-- The version space for a set of labelled examples, including infinite samples. -/
def setVersionSpace {X : Type*} (H : ConceptClass X Bool) (S : Set (X × Bool)) :
    ConceptClass X Bool :=
  {h ∈ H | ∀ p ∈ S, h p.1 = p.2}

/-- The least finite bound on the size of an inconsistent subset of every inconsistent
sample, or `⊤` if there is no such bound (Bousquet et al., Definition 3). -/
noncomputable def dualHellyNumber {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (X × Bool),
    setVersionSpace H S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧ setVersionSpace H W = ∅})

/-- An unrealizable sequence for which flipping any one label makes it realizable
(Bousquet et al., Definition 2). -/
def IsHollowStar {X : Type*} {k : ℕ} (H : ConceptClass X Bool)
    (S : LabeledSample X Bool k) : Prop :=
  ¬ Realizable H S ∧ ∀ i : Fin k,
    Realizable H (Function.update S i ((S i).1, !(S i).2))

/-- The supremum of hollow-star sequence lengths, or `⊤` for unbounded lengths
(Bousquet et al., Definition 2). -/
noncomputable def hollowStarNumber {X : Type*} (H : ConceptClass X Bool) : ℕ∞ :=
  sSup ((fun k : ℕ => (k : ℕ∞)) ''
    {k | ∃ S : LabeledSample X Bool k, IsHollowStar H S})

/-- Every inconsistent sample has a finite inconsistent subset. This is the
combinatorial closedness condition of Bousquet et al., Lemma 5. -/
def IsHellyClosed {X : Type*} (H : ConceptClass X Bool) : Prop :=
  ∀ S : Set (X × Bool), setVersionSpace H S = ∅ →
    ∃ W ⊆ S, W.Finite ∧ setVersionSpace H W = ∅

/-- Affine halfspaces with closed positive side, as in Bousquet et al., Example 1
and its footnote: a boundary point has label `true`. All linear functionals,
including the zero functional, and all real thresholds are allowed. -/
noncomputable def halfspaces (n : ℕ) : ConceptClass (EuclideanSpace ℝ (Fin n)) Bool := by
  classical
  exact {h | ∃ (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (v : ℝ),
    h = fun x => decide (v ≤ L x)}

/-- A hollow star sequence is injective: a repeated point would force two
contradictory labels on it after a one-bit flip. -/
private theorem hollowStar_injective {X : Type*} {k : ℕ} {H : ConceptClass X Bool}
    {S : LabeledSample X Bool k} (hS : IsHollowStar H S) : Function.Injective S := by
  intro i j hij
  by_contra hne
  obtain ⟨c, _, hagree⟩ := hS.2 i
  have hi := hagree i
  have hj := hagree j
  rw [Function.update_self] at hi
  rw [Function.update_of_ne (Ne.symm hne)] at hj
  rw [← hij] at hj
  have hi2 : (!(S i).2) = c (S i).1 := hi
  rw [hj] at hi2
  have hcon : ∀ b : Bool, (!b) ≠ b := fun b => by cases b <;> decide
  exact hcon _ hi2

/-- An unrealizable sample has empty set-version-space over its range. -/
private theorem setVersionSpace_range_eq_empty {X : Type*} {k : ℕ} {H : ConceptClass X Bool}
    {S : LabeledSample X Bool k} (hS : ¬ Realizable H S) :
    setVersionSpace H (Set.range S) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro h hh
  obtain ⟨hhH, hhagree⟩ := hh
  exact hS ⟨h, hhH, fun i => (hhagree (S i) (Set.mem_range_self i)).symm⟩

/-- The range of an injective `k`-sample has extended cardinality `k`. -/
private theorem encard_range_of_injective {X : Type*} {k : ℕ} {S : LabeledSample X Bool k}
    (hS : Function.Injective S) : (Set.range S).encard = k := by
  classical
  have himg : (↑(Finset.univ.image S) : Set (X × Bool)) = Set.range S := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [← himg, Set.encard_coe_eq_coe_finsetCard,
    Finset.card_image_of_injOn hS.injOn, Finset.card_univ, Fintype.card_fin]

/-- Every inconsistent subset of a hollow star's range has size at least the
star's length: a smaller subset misses some point, hence is realized by the
corresponding one-bit-flip witness. -/
private theorem le_encard_of_hollowStar_subset {X : Type*} {k : ℕ} {H : ConceptClass X Bool}
    {S : LabeledSample X Bool k} {W : Set (X × Bool)} (hS : IsHollowStar H S)
    (hsub : W ⊆ Set.range S) (hW : setVersionSpace H W = ∅) :
    (k : ℕ∞) ≤ W.encard := by
  by_contra hlt
  rw [not_le] at hlt
  have hrange : (Set.range S).encard = (k : ℕ∞) :=
    encard_range_of_injective (hollowStar_injective hS)
  have hne : W ≠ Set.range S := by
    rintro rfl
    rw [hrange] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨p, hpS, hpW⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  obtain ⟨i, rfl⟩ := hpS
  obtain ⟨c, hcH, hagree⟩ := hS.2 i
  have hcW : c ∈ setVersionSpace H W := by
    refine ⟨hcH, fun w hw => ?_⟩
    obtain ⟨j, rfl⟩ := hsub hw
    have hji : j ≠ i := by
      rintro rfl
      exact hpW hw
    have hj := hagree j
    rw [Function.update_of_ne hji] at hj
    exact hj.symm
  rw [hW] at hcW
  exact Set.notMem_empty c hcW

/-- A minimal inconsistent finite set, listed as a sequence, is a hollow star:
deleting any point leaves a realizable set, and the witness must take the
flipped label at the deleted point (else it would realize the whole set). -/
private theorem hollowStar_of_minimal {X : Type*} {H : ConceptClass X Bool}
    {W : Set (X × Bool)} {F : Finset (X × Bool)} (hF : ↑F = W)
    (hW : setVersionSpace H W = ∅)
    (hmin : ∀ V ⊆ W, V ≠ W → setVersionSpace H V ≠ ∅) :
    ∃ S : LabeledSample X Bool F.card, IsHollowStar H S := by
  classical
  have hcard : Fintype.card ↥(↑F : Set (X × Bool)) = F.card := Fintype.card_coe F
  set e : ↥(↑F : Set (X × Bool)) ≃ Fin F.card :=
    Fintype.equivFinOfCardEq hcard
  have hmem : ∀ i : Fin F.card, (fun j => (e.symm j).val) i ∈ W := by
    intro i
    rw [← hF]
    exact (e.symm i).property
  have hinj : Function.Injective (fun j : Fin F.card => (e.symm j).val) :=
    Subtype.coe_injective.comp e.symm.injective
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · rintro ⟨c, hcH, hagree⟩
    have hcW : c ∈ setVersionSpace H W := by
      refine ⟨hcH, fun p hp => ?_⟩
      rw [← hF] at hp
      have hj := hagree (e ⟨p, hp⟩)
      change ((e.symm (e ⟨p, hp⟩)).val).2 = c ((e.symm (e ⟨p, hp⟩)).val).1 at hj
      rw [Equiv.symm_apply_apply] at hj
      exact hj.symm
    rw [hW] at hcW
    exact Set.notMem_empty c hcW
  · intro i
    have hVs : W \ {(fun j => (e.symm j).val) i} ≠ W := by
      intro hcon
      have hmem' : (fun j => (e.symm j).val) i ∈ W \ {(fun j => (e.symm j).val) i} := by
        rw [hcon]
        exact hmem i
      rw [Set.mem_sdiff, Set.mem_singleton_iff] at hmem'
      exact absurd rfl hmem'.2
    obtain ⟨h, hhH, hhagree⟩ :=
      Set.nonempty_iff_ne_empty.mpr (hmin _ Set.sdiff_subset hVs)
    refine ⟨h, hhH, fun j => ?_⟩
    by_cases hji : j = i
    · rw [hji]
      have hSi : h ((fun j => (e.symm j).val) i).1 ≠ ((fun j => (e.symm j).val) i).2 := by
        intro hcon
        have hWW : h ∈ setVersionSpace H W := by
          refine ⟨hhH, fun p hp => ?_⟩
          by_cases hpi : p = (fun j => (e.symm j).val) i
          · rw [hpi]
            exact hcon
          · exact hhagree p ⟨hp, by rwa [Set.mem_singleton_iff]⟩
        rw [hW] at hWW
        exact Set.notMem_empty h hWW
      rw [Function.update_self]
      change (!((fun j => (e.symm j).val) i).2) = h ((fun j => (e.symm j).val) i).1
      exact (Bool.eq_not_iff.mpr hSi).symm
    · rw [Function.update_of_ne hji]
      have hjW : (fun j => (e.symm j).val) j ∈ W \ {(fun j => (e.symm j).val) i} := by
        refine ⟨hmem j, ?_⟩
        rw [Set.mem_singleton_iff]
        exact fun hcon => hji (hinj hcon)
      have hj := hhagree _ hjW
      exact hj.symm

/-- A minimal inconsistent finite set of `F.card` points bounds the hollow star
number from below. -/
private theorem le_hollowStarNumber_of_minimal {X : Type*} {H : ConceptClass X Bool}
    {W : Set (X × Bool)} {F : Finset (X × Bool)} (hF : ↑F = W)
    (hW : setVersionSpace H W = ∅)
    (hmin : ∀ V ⊆ W, V ≠ W → setVersionSpace H V ≠ ∅) :
    (F.card : ℕ∞) ≤ hollowStarNumber H := by
  obtain ⟨S, hS⟩ := hollowStar_of_minimal hF hW hmin
  exact le_sSup ⟨F.card, ⟨S, hS⟩, rfl⟩

/-- An extended natural below `↑m` is at most `↑(m - 1)`. -/
private theorem encard_le_of_lt_coe {e : ℕ∞} {m : ℕ} (h : e < (m : ℕ∞)) :
    e ≤ (((m - 1 : ℕ)) : ℕ∞) := by
  have htop : e ≠ ⊤ := ne_of_lt (lt_of_lt_of_le h le_top)
  obtain ⟨t, rfl⟩ := ENat.ne_top_iff_exists.mp htop
  have htm : t < m := ENat.natCast_lt_natCast.mp h
  have htm1 : t ≤ m - 1 := by omega
  exact ENat.natCast_le_natCast.mpr htm1

/-- The hollow star number is at most the dual Helly number. -/
private theorem hollow_le_dual {X : Type*} (H : ConceptClass X Bool) :
    hollowStarNumber H ≤ dualHellyNumber H := by
  unfold hollowStarNumber dualHellyNumber
  refine sSup_le fun b hb => ?_
  obtain ⟨k, hk, rfl⟩ := hb
  obtain ⟨S, hS⟩ := hk
  refine le_sInf fun c hc => ?_
  obtain ⟨m, hm, rfl⟩ := hc
  have hVS : setVersionSpace H (Set.range S) = ∅ :=
    setVersionSpace_range_eq_empty hS.1
  obtain ⟨W, hsub, hle, hW⟩ := hm _ hVS
  exact le_trans (le_encard_of_hollowStar_subset hS hsub hW) hle

/-- If the dual Helly number is finite, it is bounded by the hollow star number:
the least valid bound is attained at a minimal inconsistent set. -/
private theorem dual_le_hollow_of_lt_top {X : Type*} {H : ConceptClass X Bool}
    (hfin : dualHellyNumber H < ⊤) : dualHellyNumber H ≤ hollowStarNumber H := by
  classical
  set T : Set ℕ := {k | ∀ S : Set (X × Bool), setVersionSpace H S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧ setVersionSpace H W = ∅} with hT_def
  have hne : T.Nonempty := by
    by_contra hcon
    rw [Set.nonempty_iff_ne_empty] at hcon
    have hTe : T = ∅ := not_not.mp hcon
    change sInf ((fun k : ℕ => (k : ℕ∞)) '' T) < ⊤ at hfin
    rw [hTe, Set.image_empty, sInf_empty] at hfin
    exact lt_irrefl _ hfin
  have hPstar : sInf T ∈ T := Nat.sInf_mem hne
  have hkw : dualHellyNumber H = ((sInf T : ℕ) : ℕ∞) := by
    change sInf ((fun k : ℕ => (k : ℕ∞)) '' T) = ((sInf T : ℕ) : ℕ∞)
    refine le_antisymm (sInf_le ⟨sInf T, hPstar, rfl⟩) ?_
    refine le_sInf fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := hb
    exact ENat.natCast_le_natCast.mpr (Nat.sInf_le hk)
  by_cases hm0 : sInf T = 0
  · rw [hkw, hm0, Nat.cast_zero]
    exact zero_le
  · have hge1 : 1 ≤ sInf T := Nat.one_le_iff_ne_zero.mpr hm0
    have hnot : sInf T - 1 ∉ T := by
      intro hcon
      have hle := Nat.sInf_le hcon
      omega
    rw [hT_def, Set.mem_ofPred_eq] at hnot
    have hne2 : ∃ S₀ : Set (X × Bool), setVersionSpace H S₀ = ∅ ∧
        ∀ W ⊆ S₀, W.encard ≤ (((sInf T - 1 : ℕ)) : ℕ∞) →
          setVersionSpace H W ≠ ∅ := by
      by_contra hcon
      apply hnot
      intro S hS
      by_contra hcon2
      apply hcon
      refine ⟨S, hS, fun W hsub hle hW => hcon2 ⟨W, hsub, hle, hW⟩⟩
    obtain ⟨S₀, hS₀, hlarge⟩ := hne2
    have hPst : sInf T ∈ T := hPstar
    rw [hT_def, Set.mem_ofPred_eq] at hPst
    obtain ⟨W, hWS₀, hWle, hW⟩ := hPst S₀ hS₀
    have hWfin : W.Finite :=
      Set.encard_lt_top_iff.mp (lt_of_le_of_lt hWle (ENat.natCast_lt_top _))
    have hWcard : hWfin.toFinset.card = sInf T := by
      apply le_antisymm
      · have hle : ((hWfin.toFinset.card : ℕ) : ℕ∞) ≤ ((sInf T : ℕ) : ℕ∞) := by
          rw [← Set.Finite.encard_eq_coe_toFinset_card hWfin]
          exact hWle
        exact ENat.natCast_le_natCast.mp hle
      · by_contra hlt
        rw [not_le] at hlt
        have hle1 : hWfin.toFinset.card ≤ sInf T - 1 := by omega
        have hle2 : W.encard ≤ (((sInf T - 1 : ℕ)) : ℕ∞) := by
          rw [Set.Finite.encard_eq_coe_toFinset_card hWfin]
          exact ENat.natCast_le_natCast.mpr hle1
        exact hlarge W hWS₀ hle2 hW
    have hmin : ∀ V ⊆ W, V ≠ W → setVersionSpace H V ≠ ∅ := by
      intro V hsub hneV hV
      have hss : V ⊂ W := Set.ssubset_iff_subset_ne.mpr ⟨hsub, hneV⟩
      have hlt : V.encard < ((sInf T : ℕ) : ℕ∞) := by
        have hlt2 := (hWfin.subset hss.subset).encard_lt_encard hss
        rw [Set.Finite.encard_eq_coe_toFinset_card hWfin, hWcard] at hlt2
        exact hlt2
      have hle := encard_le_of_lt_coe hlt
      exact hlarge V (hsub.trans hWS₀) hle hV
    have hle := le_hollowStarNumber_of_minimal (Set.Finite.coe_toFinset hWfin) hW hmin
    rw [hWcard] at hle
    rw [hkw]
    exact hle

/-- If the class is Helly-closed, the dual Helly number is bounded by the hollow
star number: otherwise minimal inconsistent sets of unbounded size exist. -/
private theorem dual_le_hollow_of_closed {X : Type*} {H : ConceptClass X Bool}
    (hclosed : IsHellyClosed H) : dualHellyNumber H ≤ hollowStarNumber H := by
  classical
  by_cases hfin : dualHellyNumber H < ⊤
  · exact dual_le_hollow_of_lt_top hfin
  · have htop : dualHellyNumber H = ⊤ := le_antisymm le_top (not_lt.mp hfin)
    rw [htop, top_le_iff]
    have hunb : ∀ m : ℕ, ((m : ℕ) : ℕ∞) ≤ hollowStarNumber H := by
      intro m
      cases m with
      | zero =>
        rw [Nat.cast_zero]
        exact zero_le
      | succ m =>
        have hnotm : ¬ (∀ S : Set (X × Bool), setVersionSpace H S = ∅ → ∃ W ⊆ S,
            W.encard ≤ ((m : ℕ) : ℕ∞) ∧ setVersionSpace H W = ∅) := by
          intro hPm
          have hle : dualHellyNumber H ≤ ((m : ℕ) : ℕ∞) := by
            change sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (X × Bool),
              setVersionSpace H S = ∅ → ∃ W ⊆ S,
                W.encard ≤ (k : ℕ∞) ∧ setVersionSpace H W = ∅}) ≤ _
            exact sInf_le ⟨m, hPm, rfl⟩
          rw [htop] at hle
          exact lt_irrefl _ (lt_of_le_of_lt hle (ENat.natCast_lt_top _))
        have hne2 : ∃ S₀ : Set (X × Bool), setVersionSpace H S₀ = ∅ ∧
            ∀ W ⊆ S₀, W.encard ≤ ((m : ℕ) : ℕ∞) → setVersionSpace H W ≠ ∅ := by
          by_contra hcon
          apply hnotm
          intro S hS
          by_contra hcon2
          apply hcon
          refine ⟨S, hS, fun W hsub hle hW => hcon2 ⟨W, hsub, hle, hW⟩⟩
        obtain ⟨S₀, hS₀, hlarge⟩ := hne2
        obtain ⟨Wm, hWmS₀, hWmfin, hWm⟩ := hclosed S₀ hS₀
        set T : Set ℕ := {t : ℕ | ∃ V ⊆ Wm, setVersionSpace H V = ∅ ∧
          V.encard = ((t : ℕ) : ℕ∞)} with hT_def
        have hTne : T.Nonempty := by
          rw [hT_def]
          refine ⟨hWmfin.toFinset.card, Wm, Set.Subset.rfl, hWm, ?_⟩
          exact Set.Finite.encard_eq_coe_toFinset_card hWmfin
        have hmem : sInf T ∈ T := Nat.sInf_mem hTne
        obtain ⟨V₀, hV₀Wm, hV₀, hV₀card⟩ := hmem
        have hV₀fin : V₀.Finite := by
          rw [← Set.encard_lt_top_iff, hV₀card]
          exact ENat.natCast_lt_top _
        have hmin : ∀ V ⊆ V₀, V ≠ V₀ → setVersionSpace H V ≠ ∅ := by
          intro V hsub hneV hV
          have hVfin : V.Finite := hV₀fin.subset hsub
          have hss : V ⊂ V₀ := Set.ssubset_iff_subset_ne.mpr ⟨hsub, hneV⟩
          have hlt : V.encard < V₀.encard := (hV₀fin.subset hss.subset).encard_lt_encard hss
          have hcard : V.encard = ((hVfin.toFinset.card : ℕ) : ℕ∞) :=
            Set.Finite.encard_eq_coe_toFinset_card hVfin
          have hmemT : hVfin.toFinset.card ∈ T := by
            rw [hT_def, Set.mem_ofPred_eq]
            exact ⟨V, hsub.trans hV₀Wm, hV, hcard⟩
          have hle := Nat.sInf_le hmemT
          rw [hcard, hV₀card] at hlt
          have hlt' := ENat.natCast_lt_natCast.mp hlt
          omega
        have hgt : m < hV₀fin.toFinset.card := by
          have hltm : ((m : ℕ) : ℕ∞) < V₀.encard := by
            by_contra hcon
            rw [not_lt] at hcon
            exact hlarge V₀ (hV₀Wm.trans hWmS₀) hcon hV₀
          rw [Set.Finite.encard_eq_coe_toFinset_card hV₀fin] at hltm
          exact ENat.natCast_lt_natCast.mp hltm
        have hle := le_hollowStarNumber_of_minimal (Set.Finite.coe_toFinset hV₀fin) hV₀ hmin
        refine le_trans ?_ hle
        exact ENat.natCast_le_natCast.mpr hgt
    by_contra hne
    have hne' : hollowStarNumber H ≠ ⊤ := hne
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne'
    have hle := hunb (t + 1)
    rw [← ht] at hle
    have hcon := ENat.natCast_le_natCast.mp hle
    omega

/-- In `Fin k` with `3 ≤ k`, some index differs from two given indices. -/
private theorem exists_ne_ne {k : ℕ} (i₁ i₂ : Fin k) (hk : 3 ≤ k) :
    ∃ m : Fin k, m ≠ i₁ ∧ m ≠ i₂ := by
  classical
  have hcard : ({i₁, i₂} : Finset (Fin k)).card ≤ 2 := by
    calc ({i₁, i₂} : Finset (Fin k)).card ≤ ({i₂} : Finset (Fin k)).card + 1 :=
          Finset.card_insert_le _ _
      _ = 2 := by rw [Finset.card_singleton]
  have hlt : ({i₁, i₂} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : ({i₁, i₂} : Finset (Fin k)) ≠ Finset.univ := by
    intro hcon
    rw [hcon] at hlt
    exact lt_irrefl _ hlt
  have hss := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_of_ssubset hss
  refine ⟨m, fun hcon => hm ?_, fun hcon => hm ?_⟩
  · rw [hcon]
    exact Finset.mem_insert_self _ _
  · rw [hcon]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- An all-false sample is realizable by the singleton class: take a fresh point. -/
private theorem singleton_realizable_of_all_false {m : ℕ} {T : LabeledSample ℕ Bool m}
    (hT : ∀ i, (T i).2 = false) :
    Realizable (Set.range fun (t x : ℕ) => decide (x = t)) T := by
  classical
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (Finset.univ.image fun i => (T i).1)
  refine ⟨(fun x => decide (x = n)), Set.mem_range_self n, fun i => ?_⟩
  rw [hT i]
  have hne : (T i).1 ≠ n := by
    intro hcon
    have hmem : (T i).1 ∈ Finset.univ.image fun i => (T i).1 :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hcon] at hmem
    have hmem2 := hn hmem
    rw [Finset.mem_range] at hmem2
    exact lt_irrefl _ hmem2
  exact (decide_eq_false hne).symm

/-- The singleton class has a hollow star of length two. -/
private theorem singleton_hollowStar_two :
    IsHollowStar (Set.range fun (t x : ℕ) => decide (x = t)) (![(0, true), (1, true)]) := by
  constructor
  · rintro ⟨c, hc, hagree⟩
    obtain ⟨t, rfl⟩ := hc
    have h00 : (![(0, true), (1, true)] : Fin 2 → ℕ × Bool) 0 = (0, true) := by decide
    have h11 : (![(0, true), (1, true)] : Fin 2 → ℕ × Bool) 1 = (1, true) := by decide
    have h0 := hagree 0
    have h1 := hagree 1
    rw [h00] at h0
    rw [h11] at h1
    change true = decide (0 = t) at h0
    change true = decide (1 = t) at h1
    have ht0 : 0 = t := of_decide_eq_true h0.symm
    have ht1 : 1 = t := of_decide_eq_true h1.symm
    omega
  · intro j
    fin_cases j
    · refine ⟨(fun x => decide (x = 1)), Set.mem_range_self 1, fun i => ?_⟩
      fin_cases i <;> decide
    · refine ⟨(fun x => decide (x = 0)), Set.mem_range_self 0, fun i => ?_⟩
      fin_cases i <;> decide

/-- The singleton class has no hollow star of length three or more. Two true
labels at distinct points survive a flip at a third index. If all true labels
are at one point, unrealizability forces a false label there, and this
contradictory pair survives a flip at a third index. An all-false sample is
realizable outright, contradicting hollow-star unrealizability. -/
private theorem singleton_no_hollowStar_of_three_le {k : ℕ} {S : LabeledSample ℕ Bool k}
    (hS : IsHollowStar (Set.range fun (t x : ℕ) => decide (x = t)) S) (hk : 3 ≤ k) : False := by
  classical
  by_cases hdiff : ∃ i₁ i₂, i₁ ≠ i₂ ∧ (S i₁).2 = true ∧ (S i₂).2 = true ∧
      (S i₁).1 ≠ (S i₂).1
  · obtain ⟨i₁, i₂, hne, h1, h2, hpts⟩ := hdiff
    obtain ⟨m, hm1, hm2⟩ := exists_ne_ne i₁ i₂ hk
    obtain ⟨c, hc, hagree⟩ := hS.2 m
    obtain ⟨t, rfl⟩ := hc
    have h1' := hagree i₁
    have h2' := hagree i₂
    rw [Function.update_of_ne (Ne.symm hm1)] at h1'
    rw [Function.update_of_ne (Ne.symm hm2)] at h2'
    rw [h1] at h1'
    rw [h2] at h2'
    change true = decide ((S i₁).1 = t) at h1'
    change true = decide ((S i₂).1 = t) at h2'
    have e1 : (S i₁).1 = t := of_decide_eq_true h1'.symm
    have e2 : (S i₂).1 = t := of_decide_eq_true h2'.symm
    rw [e1, e2] at hpts
    exact hpts rfl
  · by_cases htrue : ∃ i, (S i).2 = true
    · obtain ⟨i₁, hi₁⟩ := htrue
      have hall : ∀ i, (S i).2 = true → (S i).1 = (S i₁).1 := by
        intro i hi
        by_cases hne : i = i₁
        · rw [hne]
        · by_contra hcon
          apply hdiff
          exact ⟨i, i₁, hne, hi, hi₁, hcon⟩
      have hfalse : ∃ l, (S l).2 = false ∧ (S l).1 = (S i₁).1 := by
        by_contra hcon
        apply hS.1
        refine ⟨(fun x => decide (x = (S i₁).1)), Set.mem_range_self _, fun i => ?_⟩
        by_cases hi : (S i).2 = true
        · have hpt := hall i hi
          rw [hi, hpt]
          exact (decide_eq_true rfl).symm
        · have hi2 : (S i).2 = false := Bool.eq_false_iff.mpr hi
          have hne : (S i).1 ≠ (S i₁).1 := fun hpt => hcon ⟨i, hi2, hpt⟩
          rw [hi2]
          exact (decide_eq_false hne).symm
      obtain ⟨l, hl, hptl⟩ := hfalse
      obtain ⟨m, hm1, hml⟩ := exists_ne_ne i₁ l hk
      obtain ⟨c, hc, hagree⟩ := hS.2 m
      obtain ⟨t, rfl⟩ := hc
      have h1' := hagree i₁
      have hl' := hagree l
      rw [Function.update_of_ne (Ne.symm hm1)] at h1'
      rw [Function.update_of_ne (Ne.symm hml)] at hl'
      rw [hi₁] at h1'
      rw [hl] at hl'
      change true = decide ((S i₁).1 = t) at h1'
      change false = decide ((S l).1 = t) at hl'
      have e1 : (S i₁).1 = t := of_decide_eq_true h1'.symm
      have en : (S l).1 ≠ t := of_decide_eq_false hl'.symm
      rw [hptl, e1] at en
      exact en rfl
    · have hall : ∀ i, (S i).2 = false := fun i => Bool.eq_false_iff.mpr (fun hi => htrue ⟨i, hi⟩)
      exact hS.1 (singleton_realizable_of_all_false hall)

/-- The singleton class on `ℕ` has hollow star number `2`. -/
private theorem singleton_hollowStarNumber :
    hollowStarNumber (Set.range fun (t x : ℕ) => decide (x = t)) = 2 := by
  apply le_antisymm
  · change sSup _ ≤ 2
    refine sSup_le fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨S, hS⟩ := hk
    by_cases hk2 : k ≤ 2
    · have hle : ((k : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := ENat.natCast_le_natCast.mpr hk2
      simpa using hle
    · exfalso
      have hk3 : 3 ≤ k := by omega
      exact singleton_no_hollowStar_of_three_le hS hk3
  · change (2 : ℕ∞) ≤ sSup _
    refine le_sSup ⟨2, ⟨_, singleton_hollowStar_two⟩, ?_⟩
    norm_cast

/-- The singleton class on `ℕ` has infinite dual Helly number: the all-false
sample is inconsistent, but every finite subset is realizable. -/
private theorem singleton_dualHellyNumber :
    dualHellyNumber (Set.range fun (t x : ℕ) => decide (x = t)) = ⊤ := by
  change sInf ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (ℕ × Bool),
    setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) S = ∅ → ∃ W ⊆ S,
      W.encard ≤ (k : ℕ∞) ∧
        setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) W = ∅}) = ⊤
  have hset : ((fun k : ℕ => (k : ℕ∞)) '' {k | ∀ S : Set (ℕ × Bool),
      setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) S = ∅ → ∃ W ⊆ S,
        W.encard ≤ (k : ℕ∞) ∧
          setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) W = ∅}) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨k, hk, rfl⟩ := hb
    have hSstar : setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t))
        {p : ℕ × Bool | p.2 = false} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro h hh
      obtain ⟨hhH, hhagree⟩ := hh
      obtain ⟨t, rfl⟩ := hhH
      have ht := hhagree (t, false) rfl
      change decide (t = t) = false at ht
      rw [decide_eq_true rfl] at ht
      exact absurd ht (by decide)
    obtain ⟨W, hWS, hWle, hW⟩ := hk _ hSstar
    have hall : ∀ n : ℕ, (n, false) ∈ W := by
      intro n
      by_contra hcon
      have hmem : (fun x => decide (x = n)) ∈
          setVersionSpace (Set.range fun (t x : ℕ) => decide (x = t)) W := by
        refine ⟨Set.mem_range_self n, fun p hp => ?_⟩
        have hp2 : p.2 = false := hWS hp
        have hne : p.1 ≠ n := by
          intro hcon2
          have hp_eq : p = (n, false) := Prod.ext hcon2 hp2
          apply hcon
          rw [← hp_eq]
          exact hp
        rw [hp2]
        exact decide_eq_false hne
      rw [hW] at hmem
      exact Set.notMem_empty _ hmem
    have hinf : W.Infinite := by
      refine Set.infinite_of_injective_forall_mem ?_ hall
      intro a b hab
      simpa using hab
    rw [Set.Infinite.encard_eq hinf] at hWle
    exact lt_irrefl _ (lt_of_le_of_lt hWle (ENat.natCast_lt_top _))
  rw [hset, sInf_empty]

/-- The parameter constraint imposed by one labelled point: the set of `(L, v)`
pairs consistent with it. -/
private def halfspaceConstraint (n k : ℕ)
    (S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool k) (i : Fin k) :
    Set ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) :=
  {p | (S i).2 = decide (p.2 ≤ p.1 (S i).1)}

/-- Evaluation-minus-threshold is linear on parameter space. -/
private theorem isLinearMap_eval_sub (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsLinearMap ℝ
      (fun p : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ => p.1 x - p.2) := by
  refine ⟨fun p q => ?_, fun c p => ?_⟩
  · change ((p.1 + q.1) x - (p.2 + q.2)) = ((p.1 x - p.2) + (q.1 x - q.2))
    rw [LinearMap.add_apply]
    ring
  · change ((c • p.1) x - c • p.2) = c • (p.1 x - p.2)
    rw [LinearMap.smul_apply]
    simp only [smul_eq_mul]
    ring

/-- Each one-point parameter constraint is convex. -/
private theorem convex_halfspaceConstraint (n k : ℕ)
    (S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool k) (i : Fin k) :
    Convex ℝ (halfspaceConstraint n k S i) := by
  by_cases h : (S i).2 = true
  · have hset : halfspaceConstraint n k S i =
        {p : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ | (0 : ℝ) ≤ p.1 (S i).1 - p.2} := by
      ext p
      change ((S i).2 = decide (p.2 ≤ p.1 (S i).1)) ↔ ((0 : ℝ) ≤ p.1 (S i).1 - p.2)
      rw [h]
      constructor
      · intro hcon
        have hle : p.2 ≤ p.1 (S i).1 := of_decide_eq_true hcon.symm
        exact sub_nonneg.mpr hle
      · intro hcon
        have hle : p.2 ≤ p.1 (S i).1 := sub_nonneg.mp hcon
        exact (decide_eq_true hle).symm
    rw [hset]
    exact convex_halfSpace_ge (isLinearMap_eval_sub n (S i).1) 0
  · have h2 : (S i).2 = false := Bool.eq_false_iff.mpr h
    have hset : halfspaceConstraint n k S i =
        {p : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ | p.1 (S i).1 - p.2 < (0 : ℝ)} := by
      ext p
      change ((S i).2 = decide (p.2 ≤ p.1 (S i).1)) ↔ (p.1 (S i).1 - p.2 < (0 : ℝ))
      rw [h2]
      constructor
      · intro hcon
        have hnc : ¬ p.2 ≤ p.1 (S i).1 := of_decide_eq_false hcon.symm
        have hlt : p.1 (S i).1 < p.2 := not_le.mp hnc
        exact sub_neg.mpr hlt
      · intro hcon
        have hlt : p.1 (S i).1 < p.2 := sub_neg.mp hcon
        have hnc : ¬ p.2 ≤ p.1 (S i).1 := not_le.mpr hlt
        exact (decide_eq_false hnc).symm
    rw [hset]
    exact convex_halfSpace_lt (isLinearMap_eval_sub n (S i).1) 0

/-- The parameter space `(E →ₗ[ℝ] ℝ) × ℝ` has dimension `n + 1`. -/
private theorem halfspace_finrank (n : ℕ) :
    Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) = n + 1 := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    have hb := Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rwa [Fintype.card_fin] at hb
  have hDual : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) = n :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := EuclideanSpace ℝ (Fin n))).trans hE
  rw [Module.finrank_prod, hDual, Module.finrank_self]

/-- Every hollow star for halfspaces in `ℝⁿ` has length at most `n + 2`,
by Helly's theorem in the `(n + 1)`-dimensional parameter space. -/
private theorem halfspaces_hollowStar_le {n k : ℕ}
    {S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool k}
    (hS : IsHollowStar (halfspaces n) S) : k ≤ n + 2 := by
  classical
  by_cases hkk : k ≤ n + 2
  · exact hkk
  · exfalso
    rw [not_le] at hkk
    have hproper : ∀ I : Finset (Fin k), I ⊂ Finset.univ →
        (⋂ i ∈ I, halfspaceConstraint n k S i).Nonempty := by
      intro I hss
      obtain ⟨j, _, hjI⟩ := Finset.exists_of_ssubset hss
      obtain ⟨c, hc, hagree⟩ := hS.2 j
      obtain ⟨L, v, rfl⟩ := hc
      refine ⟨(L, v), ?_⟩
      simp only [Set.mem_iInter]
      intro i hi
      have hne : i ≠ j := ne_of_mem_of_not_mem hi hjI
      have hij := hagree i
      rw [Function.update_of_ne hne] at hij
      exact hij
    have hconvex : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        Convex ℝ (halfspaceConstraint n k S i) :=
      fun i _ => convex_halfspaceConstraint n k S i
    have hfull : ¬ (⋂ i ∈ (Finset.univ : Finset (Fin k)),
        halfspaceConstraint n k S i).Nonempty := by
      intro hne
      obtain ⟨p, hp⟩ := hne
      simp only [Set.mem_iInter] at hp
      apply hS.1
      refine ⟨(fun x => decide (p.2 ≤ p.1 x)), ⟨p.1, p.2, rfl⟩, fun i => ?_⟩
      exact hp i (Finset.mem_univ i)
    have hhelly := Convex.helly_theorem' (F := halfspaceConstraint n k S)
      (s := Finset.univ) hconvex
    have hinter : ∀ I ⊆ (Finset.univ : Finset (Fin k)),
        I.card ≤ Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) + 1 →
        (⋂ i ∈ I, halfspaceConstraint n k S i).Nonempty := by
      intro I hsub hcard
      rw [halfspace_finrank] at hcard
      have hneI : I ≠ Finset.univ := by
        intro hcon
        rw [hcon, Finset.card_univ, Fintype.card_fin] at hcard
        omega
      exact hproper I (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneI⟩)
    exact hfull (hhelly hinter)

/-- A sample with an explicit separating halfspace is realizable. -/
private theorem realizable_of_separator (n m : ℕ)
    (T : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool m)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (v : ℝ)
    (h : ∀ j, (T j).2 = decide (v ≤ L (T j).1)) : Realizable (halfspaces n) T :=
  ⟨_, ⟨L, v, rfl⟩, h⟩

/-- Coordinate sums of standard basis vectors. -/
private theorem halfspace_sum_single (n : ℕ) (m : Fin n) :
    (∑ j, EuclideanSpace.single m (1 : ℝ) j) = 1 := by
  simp only [PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The separator excluding the `k`-th vertex: sum of coordinates minus
`(n + 1)` times the `k`-th coordinate. -/
private noncomputable def halfspaceExcl (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  (∑ j, EuclideanSpace.projₗ j) - ((n : ℝ) + 1) • EuclideanSpace.projₗ k

/-- The separator excluding the negative-sum vertex: sum of coordinates. -/
private noncomputable def halfspaceSum (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  ∑ j, EuclideanSpace.projₗ j

/-- Values of the excluding separator on vertices. -/
private theorem halfspaceExcl_apply (n : ℕ) (k m : Fin n) :
    halfspaceExcl n k (EuclideanSpace.single m 1) =
      1 - ((n : ℝ) + 1) * (if k = m then (1 : ℝ) else 0) := by
  unfold halfspaceExcl
  rw [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  change (∑ j, EuclideanSpace.single m (1 : ℝ) j) - ((n : ℝ) + 1) •
    EuclideanSpace.single m 1 k = _
  rw [halfspace_sum_single, smul_eq_mul]
  have hsingle : EuclideanSpace.single m (1 : ℝ) k =
      (if k = m then (1 : ℝ) else 0) := by simp
  rw [hsingle]

/-- Values of the excluding separator on the negative-sum vertex. -/
private theorem halfspaceExcl_sum (n : ℕ) (k : Fin n) :
    halfspaceExcl n k (-∑ m, EuclideanSpace.single m (1 : ℝ)) = 1 := by
  rw [map_neg]
  have hsum : halfspaceExcl n k (∑ m, EuclideanSpace.single m (1 : ℝ)) = -1 := by
    rw [map_sum]
    simp only [halfspaceExcl_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  rw [hsum, neg_neg]

/-- Values of the sum separator on vertices. -/
private theorem halfspaceSum_apply (n : ℕ) (m : Fin n) :
    halfspaceSum n (EuclideanSpace.single m 1) = 1 := by
  unfold halfspaceSum
  rw [LinearMap.sum_apply]
  change (∑ j, EuclideanSpace.single m (1 : ℝ) j) = 1
  exact halfspace_sum_single n m

/-- Values of the sum separator on the negative-sum vertex. -/
private theorem halfspaceSum_neg_sum (n : ℕ) :
    halfspaceSum n (-∑ m, EuclideanSpace.single m (1 : ℝ)) = -(n : ℝ) := by
  rw [map_neg]
  have hsum : halfspaceSum n (∑ m, EuclideanSpace.single m (1 : ℝ)) = (n : ℝ) := by
    rw [map_sum]
    simp only [halfspaceSum_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]

/-- Halfspaces in `ℝⁿ` have a hollow star of length `n + 2`: the vertices
`e₁, …, eₙ, -∑ eᵢ` labelled `true` and the origin labelled `false`. -/
private theorem halfspaces_hollowStar_exists (n : ℕ) :
    ∃ S : LabeledSample (EuclideanSpace ℝ (Fin n)) Bool (n + 2),
      IsHollowStar (halfspaces n) S := by
  classical
  set P : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.snoc (fun j => EuclideanSpace.single j 1)
      (-∑ j, EuclideanSpace.single j (1 : ℝ)) with hP_def
  set S : Fin (n + 2) → EuclideanSpace ℝ (Fin n) × Bool :=
    Fin.snoc (fun j : Fin (n + 1) => (P j, true)) (0, false) with hS_def
  have hS_castSucc : ∀ j : Fin (n + 1), S j.castSucc = (P j, true) := by
    intro j
    rw [hS_def, Fin.snoc_castSucc]
  have hS_last : S (Fin.last (n + 1)) = (0, false) := by
    rw [hS_def, Fin.snoc_last]
  have hP_castSucc : ∀ m : Fin n, P m.castSucc = EuclideanSpace.single m 1 := by
    intro m
    rw [hP_def, Fin.snoc_castSucc]
  have hP_last : P (Fin.last n) = -∑ j, EuclideanSpace.single j (1 : ℝ) := by
    rw [hP_def, Fin.snoc_last]
  refine ⟨S, ?_, ?_⟩
  · rintro ⟨c, hc, hagree⟩
    obtain ⟨L, v, rfl⟩ := hc
    have hLP : ∀ j : Fin (n + 1), v ≤ L (P j) := by
      intro j
      have hj := hagree j.castSucc
      rw [hS_castSucc] at hj
      change true = decide (v ≤ L (P j)) at hj
      exact of_decide_eq_true hj.symm
    have hlast := hagree (Fin.last (n + 1))
    rw [hS_last] at hlast
    change false = decide (v ≤ L 0) at hlast
    have hsum0 : ∑ j : Fin (n + 1), P j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [hP_castSucc, hP_last]
      exact add_neg_cancel _
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hpos
    have hL0 : L 0 = (((n : ℝ) + 1)⁻¹) • ∑ j : Fin (n + 1), L (P j) := by
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) =
          (((n : ℝ) + 1)⁻¹) • ∑ j : Fin (n + 1), P j := by
        rw [hsum0, smul_zero]
      rw [h0, map_smul, map_sum]
    have hge : (((n : ℝ) + 1)⁻¹) • ∑ _j : Fin (n + 1), v ≤
        (((n : ℝ) + 1)⁻¹) • ∑ j : Fin (n + 1), L (P j) := by
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hLP j)
        (inv_nonneg.mpr hpos.le)
    have havg : (((n : ℝ) + 1)⁻¹) • ∑ _j : Fin (n + 1), v = v := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
      have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by norm_cast
      rw [hcast, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have havg2 : v ≤ L 0 := by
      rw [hL0, ← havg]
      exact hge
    have hcon : decide (v ≤ L 0) = true := decide_eq_true havg2
    rw [hcon] at hlast
    exact absurd hlast (by decide)
  · intro i
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      refine realizable_of_separator n _ _ 0 0 fun j => ?_
      have htrue : ∀ y : EuclideanSpace ℝ (Fin n),
          true = decide ((0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) y) := by
        intro y
        rw [LinearMap.zero_apply]
        exact (decide_eq_true le_rfl).symm
      by_cases hji : j = Fin.last (n + 1)
      · rw [hji, Function.update_self, hS_last]
        exact htrue _
      · rw [Function.update_of_ne hji]
        obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hji
        rw [hS_castSucc]
        exact htrue _
    · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      by_cases hi' : i' = Fin.last n
      · subst hi'
        refine realizable_of_separator n _ _ (halfspaceSum n) (1 / 2) fun j => ?_
        have hL0 : halfspaceSum n 0 = 0 := map_zero _
        have hq : halfspaceSum n (-∑ m, EuclideanSpace.single m (1 : ℝ)) < 1 / 2 := by
          rw [halfspaceSum_neg_sum]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          linarith
        by_cases hji : j = (Fin.last n).castSucc
        · rw [hji, Function.update_self, hS_castSucc, hP_last]
          change false = decide ((1 / 2 : ℝ) ≤
            halfspaceSum n (-∑ m, EuclideanSpace.single m 1))
          exact (decide_eq_false (not_le.mpr hq)).symm
        · rw [Function.update_of_ne hji]
          by_cases hjl : j = Fin.last (n + 1)
          · rw [hjl, hS_last]
            change false = decide ((1 / 2 : ℝ) ≤ halfspaceSum n 0)
            rw [hL0]
            exact (decide_eq_false (by norm_num)).symm
          · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
            rw [hS_castSucc]
            have hj' : j' ≠ Fin.last n := by
              intro hcon
              apply hji
              rw [hcon]
            obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hj'
            rw [hP_castSucc, halfspaceSum_apply]
            exact (decide_eq_true (by norm_num)).symm
      · obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hi'
        have hPi' : P k.castSucc = EuclideanSpace.single k 1 := hP_castSucc k
        have hL0 : halfspaceExcl n k 0 = 0 := map_zero _
        have hL_excl : halfspaceExcl n k (P k.castSucc) < 1 / 2 := by
          rw [hPi', halfspaceExcl_apply, ite_eq_left rfl, mul_one]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          linarith
        have hL_incl : ∀ j' : Fin (n + 1), j' ≠ k.castSucc →
            (1 / 2 : ℝ) ≤ halfspaceExcl n k (P j') := by
          intro j' hj'
          by_cases hjl : j' = Fin.last n
          · subst hjl
            rw [hP_last, halfspaceExcl_sum]
            norm_num
          · obtain ⟨m, rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
            have hmk : m ≠ k := by
              intro hcon
              apply hj'
              rw [hcon]
            rw [hP_castSucc, halfspaceExcl_apply, ite_eq_right (Ne.symm hmk), mul_zero, sub_zero]
            norm_num
        refine realizable_of_separator n _ _ (halfspaceExcl n k) (1 / 2) fun j => ?_
        by_cases hji : j = (k.castSucc).castSucc
        · rw [hji, Function.update_self, hS_castSucc]
          change false = decide ((1 / 2 : ℝ) ≤ halfspaceExcl n k (P k.castSucc))
          exact (decide_eq_false (not_le.mpr hL_excl)).symm
        · rw [Function.update_of_ne hji]
          by_cases hjl : j = Fin.last (n + 1)
          · rw [hjl, hS_last]
            change false = decide ((1 / 2 : ℝ) ≤ halfspaceExcl n k 0)
            rw [hL0]
            exact (decide_eq_false (by norm_num)).symm
          · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hjl
            rw [hS_castSucc]
            have hj' : j' ≠ k.castSucc := by
              intro hcon
              apply hji
              rw [hcon]
            change true = decide ((1 / 2 : ℝ) ≤ halfspaceExcl n k (P j'))
            exact (decide_eq_true (hL_incl j' hj')).symm

/-- Affine halfspaces in `ℝⁿ` have hollow star number `n + 2`. -/
private theorem halfspaces_hollowStarNumber (n : ℕ) :
    hollowStarNumber (halfspaces n) = ((n + 2 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · change sSup _ ≤ _
    refine sSup_le fun b hb => ?_
    obtain ⟨k, hk, rfl⟩ := hb
    obtain ⟨S, hS⟩ := hk
    have hle : k ≤ n + 2 := halfspaces_hollowStar_le hS
    have hle2 : ((k : ℕ) : ℕ∞) ≤ (((n + 2 : ℕ)) : ℕ∞) :=
      ENat.natCast_le_natCast.mpr hle
    simpa using hle2
  · change (((n + 2 : ℕ)) : ℕ∞) ≤ sSup _
    obtain ⟨S, hS⟩ := halfspaces_hollowStar_exists n
    exact le_sSup ⟨n + 2, ⟨S, hS⟩, rfl⟩

/-- The hollow star number is at most the dual Helly number. They are equal if the
dual Helly number is finite or if the class is closed: every inconsistent sample,
finite or infinite, has a finite inconsistent subset.

For the singleton class on `ℕ`, the hollow star number is `2` and the dual Helly
number is infinite. Affine halfspaces in `ℝⁿ`, with closed positive side and with
the zero functional allowed, have hollow star number `n + 2`, including `n = 0`.

Source: O. Bousquet, S. Hanneke, S. Moran and N. Zhivotovskiy,
*Proper Learning, Helly Number, and an Optimal SVM Bound*, COLT 2020,
arXiv:2005.11818, Definitions 2 and 3, Lemma 5 and Examples 1 and 3. -/
public theorem hollowStarNumber_le_dualHellyNumber {X : Type*} (H : ConceptClass X Bool) :
    hollowStarNumber H ≤ dualHellyNumber H ∧
      ((dualHellyNumber H < ⊤ ∨ IsHellyClosed H) →
        hollowStarNumber H = dualHellyNumber H) ∧
      (let Hs : ConceptClass ℕ Bool := Set.range (fun t x => decide (x = t))
       hollowStarNumber Hs = 2 ∧ dualHellyNumber Hs = ⊤) ∧
      ∀ n : ℕ, hollowStarNumber (halfspaces n) = n + 2
    := by
  refine ⟨hollow_le_dual H, ?_, ?_, ?_⟩
  · intro h
    rcases h with hfin | hclosed
    · exact le_antisymm (hollow_le_dual H) (dual_le_hollow_of_lt_top hfin)
    · exact le_antisymm (hollow_le_dual H) (dual_le_hollow_of_closed hclosed)
  · exact ⟨singleton_hollowStarNumber, singleton_dualHellyNumber⟩
  · intro n
    rw [halfspaces_hollowStarNumber n]
    norm_cast

end Cslib.MachineLearning.PACLearning

end
