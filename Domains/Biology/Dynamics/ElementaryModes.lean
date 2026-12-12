/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Elementary modes and extreme rays after splitting reversible reactions

Steady-state flux cones, support-minimal elementary modes, extreme-ray representatives,
and the forward/backward splitting of reversible reactions. In a network of irreversible
reactions, the support of an elementary mode determines it up to a positive factor, and an
elementary mode involves at most `rank N + 1` reactions
(`elementaryMode_determined_by_support`); the rank criterion for extreme rays of a general
pointed polyhedral cone is `MetaMathlibExt.hull_singleton_isFaceOf_dual_range_iff_rank`.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, Lemma 1 and Theorem 1
(proofs in Methods), and, for the support criterion, Results, "The binary approach", Lemma 2 and
Eqs. (14)–(15), https://doi.org/10.1186/1471-2105-5-175.
-/

@[expose] public section

namespace WantedExt.Biology.ElementaryModesWanted

open scoped Matrix

/-- Steady-state fluxes with nonnegative coordinates on the irreversible reactions. -/
noncomputable def fluxCone {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (irrev : Set R) : PointedCone ℝ (R → ℝ) where
  carrier := {v | N *ᵥ v = 0 ∧ ∀ i ∈ irrev, 0 ≤ v i}
  zero_mem' := by simp
  add_mem' := by
    rintro v w ⟨hv, hvpos⟩ ⟨hw, hwpos⟩
    exact ⟨by simp [Matrix.mulVec_add, hv, hw],
      fun i hi => add_nonneg (hvpos i hi) (hwpos i hi)⟩
  smul_mem' := by
    rintro ⟨a, ha⟩ v ⟨hv, hvpos⟩
    exact ⟨by simpa [Matrix.mulVec_smul] using congrArg (fun w => a • w) hv,
      fun i hi => mul_nonneg ha (hvpos i hi)⟩

/-- A nonzero feasible flux with no nonzero feasible flux of strictly smaller support. -/
def IsElementaryMode {R : Type*} (P : PointedCone ℝ (R → ℝ)) (v : R → ℝ) : Prop :=
  v ∈ P ∧ v ≠ 0 ∧
    ∀ w : R → ℝ, w ∈ P → w ≠ 0 → ¬ Function.support w ⊂ Function.support v

/-- A nonzero feasible representative whose nonnegative ray is a face of the cone. -/
def IsExtremeRay {R : Type*} (P : PointedCone ℝ (R → ℝ)) (v : R → ℝ) : Prop :=
  v ∈ P ∧ v ≠ 0 ∧ (PointedCone.hull ℝ {v}).IsFaceOf P

/-- One forward copy of every reaction and one backward copy of each reversible reaction. -/
abbrev SplitReaction {q : ℕ} (rev : Finset (Fin q)) :=
  Fin q ⊕ {i : Fin q // i ∈ rev}

/-- The split stoichiometric matrix `[N, -N_rev]`; every split reaction is irreversible. -/
def splitMatrix {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) : Matrix (Fin m) (SplitReaction rev) ℝ :=
  fun k => Sum.elim (N k) (fun i => -N k i.val)

/-- Reconfigure a flux by its positive and negative parts on reversible reactions. -/
noncomputable def reconfigure {q : ℕ} (rev : Finset (Fin q)) (v : Fin q → ℝ) :
    SplitReaction rev → ℝ :=
  Sum.elim (fun i => if i ∈ rev then max (v i) 0 else v i)
    (fun i => max (-v i.val) 0)

/-- Recover the original flux by subtracting each backward copy from its forward copy. -/
noncomputable def mapBack {q : ℕ} (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ) :
    Fin q → ℝ :=
  fun i => w (.inl i) - if hi : i ∈ rev then w (.inr ⟨i, hi⟩) else 0

/-- Unit flux on the forward and backward copies of one reversible reaction. -/
def twoCycle {q : ℕ} (rev : Finset (Fin q)) (i : {i : Fin q // i ∈ rev}) :
    SplitReaction rev → ℝ :=
  fun j => if j = .inl i.val ∨ j = .inr i then 1 else 0

/-- Positive multiples of futile two-cycles whose original stoichiometric column is nonzero. -/
def IsFutileTwoCycle {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ) : Prop :=
  ∃ i : {i : Fin q // i ∈ rev}, (fun k => N k i.val) ≠ 0 ∧
    ∃ a : ℝ, 0 < a ∧ w = a • twoCycle rev i

private theorem elementary_proportional_of_pos {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (irrev : Set R) (v w : R → ℝ)
    (hv : IsElementaryMode (fluxCone N irrev) v) (hw : N *ᵥ w = 0)
    (hs : Function.support w ⊆ Function.support v)
    (k : R) (hk : 0 < w k / v k) : ∃ a : ℝ, 0 < a ∧ w = a • v := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w j / v j)
    ⟨k, Finset.mem_univ k⟩
  let a := w i / v i
  have ha : 0 < a := lt_of_lt_of_le hk (hi k (Finset.mem_univ k))
  have hvi : v i ≠ 0 := by
    intro h
    simp [a, h] at ha
  have hx : a • v - w ∈ fluxCone N irrev := by
    refine ⟨by simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hv.1.1, hw], ?_⟩
    intro j hj
    change 0 ≤ a * v j - w j
    by_cases hvj : v j = 0
    · have hwj : w j = 0 := by
        by_contra h
        exact (hs h) hvj
      simp [hvj, hwj]
    · have hp : 0 < v j := lt_of_le_of_ne (hv.1.2 j hj) (Ne.symm hvj)
      have h := (div_le_iff₀ hp).mp (hi j (Finset.mem_univ j))
      dsimp [a]
      nlinarith
  have hsub : Function.support (a • v - w) ⊆ Function.support v := by
    intro j hj
    by_contra h
    have hvj : v j = 0 := not_not.mp h
    have hwj : w j = 0 := by
      by_contra h'
      exact h (hs h')
    exact hj (by simp [hvj, hwj])
  have hzero : (a • v - w) i = 0 := by
    change a * v i - w i = 0
    rw [sub_eq_zero]
    exact div_mul_cancel₀ _ hvi
  have heq : a • v - w = 0 := by
    by_contra h
    apply hv.2.2 _ hx h
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro he
    have hmem : i ∈ Function.support (a • v - w) := he.symm ▸ hvi
    exact hmem hzero
  exact ⟨a, ha, (sub_eq_zero.mp heq).symm⟩

private theorem elementary_kernel_proportional {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (irrev : Set R) (v w : R → ℝ)
    (hv : IsElementaryMode (fluxCone N irrev) v) (hw : N *ᵥ w = 0)
    (hs : Function.support w ⊆ Function.support v) : ∃ a : ℝ, w = a • v := by
  classical
  by_cases hw0 : w = 0
  · exact ⟨0, by simp [hw0]⟩
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h
    apply hw0
    ext k
    simpa using not_exists.mp h k
  have hvk : v k ≠ 0 := hs hk
  have hr : w k / v k ≠ 0 := div_ne_zero hk hvk
  rcases lt_or_gt_of_ne hr with hr | hr
  · have hneg : 0 < (-w) k / v k := by
      change 0 < -w k / v k
      rw [neg_div]
      exact neg_pos.mpr hr
    obtain ⟨a, _, ha⟩ := elementary_proportional_of_pos N irrev v (-w) hv
      (by simp [Matrix.mulVec_neg, hw]) (by simpa using hs) k hneg
    refine ⟨-a, ?_⟩
    simpa using congrArg Neg.neg ha
  · obtain ⟨a, _, ha⟩ := elementary_proportional_of_pos N irrev v w hv hw hs k hr
    exact ⟨a, ha⟩

private theorem elementary_of_kernel_proportional {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (irrev : Set R) (v : R → ℝ)
    (hv : v ∈ fluxCone N irrev) (hv0 : v ≠ 0)
    (hp : ∀ w : R → ℝ, N *ᵥ w = 0 →
      Function.support w ⊆ Function.support v → ∃ a : ℝ, w = a • v) :
    IsElementaryMode (fluxCone N irrev) v := by
  refine ⟨hv, hv0, ?_⟩
  intro w hw hw0 hs
  obtain ⟨a, rfl⟩ := hp w hw.1 hs.le
  have ha : a ≠ 0 := by
    intro h
    exact hw0 (by simp [h])
  apply (Set.ssubset_iff_subset_ne.mp hs).2
  ext i
  simp [Function.mem_support, ha]

private theorem nonnegative_domination {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (v w : R → ℝ)
    (hv : v ∈ fluxCone N Set.univ) (hv0 : v ≠ 0)
    (hw : w ∈ fluxCone N Set.univ)
    (hs : Function.support w ⊆ Function.support v) :
    ∃ a : ℝ, 0 ≤ a ∧ a • v - w ∈ fluxCone N Set.univ := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    apply hv0
    ext k
    simpa using not_exists.mp h k
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w j / v j)
    ⟨k, Finset.mem_univ k⟩
  let a := max (w i / v i) 0
  refine ⟨a, le_max_right _ _, ?_⟩
  refine ⟨by simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hv.1, hw.1], ?_⟩
  intro j _
  change 0 ≤ a * v j - w j
  by_cases hvj : v j = 0
  · have hwj : w j = 0 := by
      by_contra h
      exact hs h hvj
    simp [hvj, hwj]
  · have hp : 0 < v j := lt_of_le_of_ne (hv.2 j (Set.mem_univ j)) (Ne.symm hvj)
    have hratio : w j / v j ≤ a := (hi j (Finset.mem_univ j)).trans (le_max_left _ _)
    have h := (div_le_iff₀ hp).mp hratio
    linarith

private theorem irreversible_iff_extreme {M R : Type*} [Fintype R]
    (N : Matrix M R ℝ) (v : R → ℝ) :
    IsElementaryMode (fluxCone N Set.univ) v ↔
      IsExtremeRay (fluxCone N Set.univ) v := by
  constructor
  · intro hv
    refine ⟨hv.1, hv.2.1, PointedCone.IsFaceOf.of_mem_of_add_mem_left ?_ ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
      exact (fluxCone N Set.univ).smul_mem ha hv.1
    · intro x y hx hy hxy
      obtain ⟨a, _, ha⟩ := PointedCone.mem_hull_singleton.mp hxy
      have hs : Function.support x ⊆ Function.support v := by
        intro i hi
        by_contra h
        have hvi : v i = 0 := not_not.mp h
        have he := congrFun ha i
        have hxi := hx.2 i (Set.mem_univ i)
        have hyi := hy.2 i (Set.mem_univ i)
        change a * v i = x i + y i at he
        rw [hvi, mul_zero] at he
        exact hi (by linarith)
      obtain ⟨b, hb⟩ := elementary_kernel_proportional N Set.univ v x hv hx.1 hs
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h
        apply hv.2.1
        ext i
        simpa using not_exists.mp h i
      have hvi : 0 < v i := lt_of_le_of_ne (hv.1.2 i (Set.mem_univ i)) (Ne.symm hi)
      have hbi : 0 ≤ b := by
        have he := congrFun hb i
        change x i = b * v i at he
        have hp := hx.2 i (Set.mem_univ i)
        nlinarith
      exact PointedCone.mem_hull_singleton.mpr ⟨b, hbi, hb.symm⟩
  · intro hv
    refine ⟨hv.1, hv.2.1, ?_⟩
    intro w hw hw0 hs
    obtain ⟨a, ha, hdiff⟩ := nonnegative_domination N v w hv.1 hv.2.1 hw hs.le
    have hsum : w + (a • v - w) ∈ PointedCone.hull ℝ {v} := by
      have he : w + (a • v - w) = a • v := by abel
      rw [he]
      exact PointedCone.mem_hull_singleton.mpr ⟨a, ha, rfl⟩
    have hwray := hv.2.2.mem_of_add_mem_left hw hdiff hsum
    obtain ⟨b, hb, he⟩ := PointedCone.mem_hull_singleton.mp hwray
    have hb0 : b ≠ 0 := by
      intro h
      exact hw0 (by rw [← he, h, zero_smul])
    apply (Set.ssubset_iff_subset_ne.mp hs).2
    rw [← he]
    ext i
    simp [Function.mem_support, hb0]

private theorem mapBack_reconfigure {q : ℕ} (rev : Finset (Fin q)) (v : Fin q → ℝ) :
    mapBack rev (reconfigure rev v) = v := by
  ext i
  by_cases hi : i ∈ rev
  · by_cases hv : 0 ≤ v i
    · simp [mapBack, reconfigure, hi, max_eq_left hv, max_eq_right (neg_nonpos.mpr hv)]
    · have h := le_of_lt (lt_of_not_ge hv)
      simp [mapBack, reconfigure, hi, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [mapBack, reconfigure, hi]

private theorem split_mulVec {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ) :
    splitMatrix N rev *ᵥ w = N *ᵥ mapBack rev w := by
  classical
  ext k
  simp only [Matrix.mulVec, dotProduct, splitMatrix, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, mapBack, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  congr 1
  have hz : (∑ i : {i : Fin q // i ∉ rev},
      N k i.val * (if hi : i.val ∈ rev then w (.inr ⟨i.val, hi⟩) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [dite_eq_right i.property, mul_zero]
  have h := Fintype.sum_subtype_add_sum_subtype (fun i : Fin q => i ∈ rev)
    (fun i => N k i * if hi : i ∈ rev then w (.inr ⟨i, hi⟩) else 0)
  rw [hz, add_zero] at h
  convert congrArg Neg.neg h using 1
  congr 1
  apply Finset.sum_congr
  · ext i
    simp
  · intro i _
    simp only [dite_eq_left i.property]

private theorem reconfigure_mem {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (v : Fin q → ℝ)
    (hv : v ∈ fluxCone N {i | i ∉ rev}) :
    reconfigure rev v ∈ fluxCone (splitMatrix N rev) Set.univ := by
  refine ⟨by rw [split_mulVec, mapBack_reconfigure]; exact hv.1, ?_⟩
  intro j _
  cases j with
  | inl i =>
    change 0 ≤ if i ∈ rev then max (v i) 0 else v i
    split_ifs with hi
    · exact le_max_right _ _
    · exact hv.2 i hi
  | inr i => exact le_max_right _ _

private theorem mapBack_mem {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ)
    (hw : w ∈ fluxCone (splitMatrix N rev) Set.univ) :
    mapBack rev w ∈ fluxCone N {i | i ∉ rev} := by
  refine ⟨by rw [← split_mulVec]; exact hw.1, ?_⟩
  intro i hi
  change i ∉ rev at hi
  simpa [mapBack, hi] using hw.2 (.inl i) (Set.mem_univ _)

private theorem mapBack_smul {q : ℕ} (rev : Finset (Fin q)) (a : ℝ)
    (w : SplitReaction rev → ℝ) : mapBack rev (a • w) = a • mapBack rev w := by
  ext i
  by_cases hi : i ∈ rev <;> simp [mapBack, hi, mul_sub]

private noncomputable def signedLift {q : ℕ} (rev : Finset (Fin q))
    (v u : Fin q → ℝ) : SplitReaction rev → ℝ :=
  Sum.elim (fun i => if i ∈ rev ∧ v i < 0 then 0 else u i)
    (fun i => if v i.val < 0 then -u i.val else 0)

private theorem mapBack_signedLift {q : ℕ} (rev : Finset (Fin q))
    (v u : Fin q → ℝ) : mapBack rev (signedLift rev v u) = u := by
  ext i
  by_cases hi : i ∈ rev <;> by_cases hv : v i < 0 <;>
    simp [mapBack, signedLift, hi, hv]

private theorem signedLift_self {q : ℕ} (rev : Finset (Fin q)) (v : Fin q → ℝ) :
    signedLift rev v v = reconfigure rev v := by
  ext j
  cases j with
  | inl i =>
    by_cases hi : i ∈ rev
    · by_cases hv : v i < 0
      · simp [signedLift, reconfigure, hi, hv, max_eq_right hv.le]
      · simp [signedLift, reconfigure, hi, hv, max_eq_left (le_of_not_gt hv)]
    · simp [signedLift, reconfigure, hi]
  | inr i =>
    by_cases hv : v i.val < 0
    · simp [signedLift, reconfigure, hv, max_eq_left (neg_nonneg.mpr hv.le)]
    · simp [signedLift, reconfigure, hv, max_eq_right (neg_nonpos.mpr (le_of_not_gt hv))]

private theorem signedLift_smul {q : ℕ} (rev : Finset (Fin q)) (v u : Fin q → ℝ)
    (a : ℝ) : signedLift rev v (a • u) = a • signedLift rev v u := by
  ext j
  cases j with
  | inl i => by_cases hi : i ∈ rev ∧ v i < 0 <;> simp [signedLift, hi]
  | inr i => by_cases hi : v i.val < 0 <;> simp [signedLift, hi]

private theorem signedLift_support {q : ℕ} (rev : Finset (Fin q)) (v u : Fin q → ℝ)
    (hs : Function.support u ⊆ Function.support v) :
    Function.support (signedLift rev v u) ⊆ Function.support (reconfigure rev v) := by
  intro j hj
  cases j with
  | inl i =>
    by_cases hi : i ∈ rev
    · by_cases hv : v i < 0
      · simp [signedLift, hi, hv] at hj
      · have hui : u i ≠ 0 := by simpa [signedLift, hi, hv] using hj
        have hvi : v i ≠ 0 := hs hui
        simpa [reconfigure, hi, max_eq_left (le_of_not_gt hv)] using hvi
    · have hui : u i ≠ 0 := by simpa [signedLift, hi] using hj
      simpa [reconfigure, hi] using hs hui
  | inr i =>
    by_cases hv : v i.val < 0
    · simp [reconfigure, max_eq_left (neg_nonneg.mpr hv.le), ne_of_lt hv]
    · simp [signedLift, hv] at hj

private theorem signedLift_mapBack {q : ℕ} (rev : Finset (Fin q)) (v : Fin q → ℝ)
    (w : SplitReaction rev → ℝ)
    (hs : Function.support w ⊆ Function.support (reconfigure rev v)) :
    signedLift rev v (mapBack rev w) = w := by
  have hz : ∀ j, reconfigure rev v j = 0 → w j = 0 := by
    intro j hj
    by_contra h
    exact hs h hj
  ext j
  cases j with
  | inl i =>
    by_cases hi : i ∈ rev
    · by_cases hv : v i < 0
      · have hf : w (.inl i) = 0 := hz _ (by simp [reconfigure, hi, max_eq_right hv.le])
        simp [signedLift, hi, hv, hf]
      · have hb : w (.inr ⟨i, hi⟩) = 0 :=
          hz _ (by simp [reconfigure, max_eq_right (neg_nonpos.mpr (le_of_not_gt hv))])
        simp [signedLift, mapBack, hi, hv, hb]
    · simp [signedLift, mapBack, hi]
  | inr i =>
    by_cases hv : v i.val < 0
    · have hf : w (.inl i.val) = 0 :=
        hz _ (by simp [reconfigure, i.property, max_eq_right hv.le])
      simp [signedLift, mapBack, hv, hf]
    · have hb : w (.inr i) = 0 :=
        hz _ (by simp [reconfigure, max_eq_right (neg_nonpos.mpr (le_of_not_gt hv))])
      simp [signedLift, hv, hb]

private theorem mapBack_support {q : ℕ} (rev : Finset (Fin q)) (v : Fin q → ℝ)
    (w : SplitReaction rev → ℝ)
    (hs : Function.support w ⊆ Function.support (reconfigure rev v)) :
    Function.support (mapBack rev w) ⊆ Function.support v := by
  intro i hi
  by_contra hv
  have hvi : v i = 0 := not_not.mp hv
  have hf : w (.inl i) = 0 := by
    by_contra h
    have hr := hs h
    simp [reconfigure, hvi] at hr
  by_cases hir : i ∈ rev
  · have hb : w (.inr ⟨i, hir⟩) = 0 := by
      by_contra h
      have hr := hs h
      simp [reconfigure, hvi] at hr
    exact hi (by simp [mapBack, hir, hf, hb])
  · exact hi (by simp [mapBack, hir, hf])

private theorem reconfigure_elementary_iff {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (v : Fin q → ℝ) :
    IsElementaryMode (fluxCone (splitMatrix N rev) Set.univ) (reconfigure rev v) ↔
      IsElementaryMode (fluxCone N {i | i ∉ rev}) v := by
  constructor
  · intro hv
    have hmem : v ∈ fluxCone N {i | i ∉ rev} := by
      simpa only [mapBack_reconfigure] using mapBack_mem N rev _ hv.1
    have hnz : v ≠ 0 := by
      intro h
      apply hv.2.1
      ext j
      cases j <;> simp [h, reconfigure]
    apply elementary_of_kernel_proportional N {i | i ∉ rev} v hmem hnz
    intro u hu hs
    obtain ⟨a, ha⟩ := elementary_kernel_proportional (splitMatrix N rev) Set.univ
      (reconfigure rev v) (signedLift rev v u) hv
      (by rw [split_mulVec, mapBack_signedLift]; exact hu) (signedLift_support rev v u hs)
    refine ⟨a, ?_⟩
    simpa only [mapBack_signedLift, mapBack_smul, mapBack_reconfigure] using
      congrArg (mapBack rev) ha
  · intro hv
    have hnz : reconfigure rev v ≠ 0 := by
      intro h
      apply hv.2.1
      have he := congrArg (mapBack rev) h
      rw [mapBack_reconfigure] at he
      ext i
      simpa [mapBack] using congrFun he i
    apply elementary_of_kernel_proportional (splitMatrix N rev) Set.univ
      (reconfigure rev v) (reconfigure_mem N rev v hv.1) hnz
    intro w hw hs
    obtain ⟨a, ha⟩ := elementary_kernel_proportional N {i | i ∉ rev} v
      (mapBack rev w) hv (by rw [← split_mulVec]; exact hw) (mapBack_support rev v w hs)
    refine ⟨a, ?_⟩
    rw [← signedLift_mapBack rev v w hs, ha, signedLift_smul, signedLift_self]

private theorem twoCycle_eq_single {q : ℕ} (rev : Finset (Fin q))
    (i : {i : Fin q // i ∈ rev}) :
    twoCycle rev i = Pi.single (.inl i.val) 1 + Pi.single (.inr i) 1 := by
  ext j
  by_cases hf : j = .inl i.val
  · subst j
    simp [twoCycle]
  · by_cases hb : j = .inr i
    · subst j
      simp [twoCycle]
    · simp [twoCycle, hf, hb]

private theorem mapBack_twoCycle {q : ℕ} (rev : Finset (Fin q))
    (i : {i : Fin q // i ∈ rev}) : mapBack rev (twoCycle rev i) = 0 := by
  ext j
  by_cases hj : j = i.val
  · subst j
    simp [mapBack, twoCycle, i.property]
  · by_cases hr : j ∈ rev
    · simp [mapBack, twoCycle, hr, hj, Subtype.ext_iff]
    · simp [mapBack, twoCycle, hr, hj]

private theorem twoCycle_mem {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (i : {i : Fin q // i ∈ rev}) :
    twoCycle rev i ∈ fluxCone (splitMatrix N rev) Set.univ := by
  refine ⟨by rw [split_mulVec, mapBack_twoCycle, Matrix.mulVec_zero], ?_⟩
  intro j _
  simp only [twoCycle]
  split_ifs <;> simp

private theorem twoCycle_ne_zero {q : ℕ} (rev : Finset (Fin q))
    (i : {i : Fin q // i ∈ rev}) : twoCycle rev i ≠ 0 := by
  intro h
  have he := congrFun h (.inl i.val)
  simp [twoCycle] at he

private theorem reconfigure_mapBack_disjoint {q : ℕ} (rev : Finset (Fin q))
    (w : SplitReaction rev → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hd : ∀ i : {i : Fin q // i ∈ rev}, w (.inl i.val) = 0 ∨ w (.inr i) = 0) :
    reconfigure rev (mapBack rev w) = w := by
  ext j
  cases j with
  | inl i =>
    by_cases hi : i ∈ rev
    · rcases hd ⟨i, hi⟩ with hf | hb
      · simp [reconfigure, mapBack, hi, hf, max_eq_right (neg_nonpos.mpr (hw _))]
      · simp [reconfigure, mapBack, hi, hb, max_eq_left (hw _)]
    · simp [reconfigure, mapBack, hi]
  | inr i =>
    rcases hd i with hf | hb
    · simp [reconfigure, mapBack, hf, max_eq_left (hw _)]
    · simp [reconfigure, mapBack, hb, max_eq_right (neg_nonpos.mpr (hw _))]

private theorem reconfigure_not_futile {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (v : Fin q → ℝ) :
    ¬ IsFutileTwoCycle N rev (reconfigure rev v) := by
  rintro ⟨i, _, a, ha, he⟩
  have hf := congrFun he (.inl i.val)
  have hb := congrFun he (.inr i)
  simp only [reconfigure, Sum.elim_inl, Sum.elim_inr, i.property, ite_eq_left,
    Pi.smul_apply, smul_eq_mul, twoCycle, true_or, mul_one, or_true] at hf hb
  by_cases hv : 0 ≤ v i.val
  · rw [max_eq_right (neg_nonpos.mpr hv)] at hb
    linarith
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hv))] at hf
    linarith

private theorem futile_elementary {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ) (hw : IsFutileTwoCycle N rev w) :
    IsElementaryMode (fluxCone (splitMatrix N rev) Set.univ) w := by
  classical
  obtain ⟨i, hcol, a, ha, rfl⟩ := hw
  have hnz : a • twoCycle rev i ≠ 0 := by
    exact smul_ne_zero ha.ne' (twoCycle_ne_zero rev i)
  apply elementary_of_kernel_proportional (splitMatrix N rev) Set.univ
    (a • twoCycle rev i) ((fluxCone (splitMatrix N rev) Set.univ).smul_mem ha.le
      (twoCycle_mem N rev i)) hnz
  intro z hz hs
  have hzoff : ∀ j, j ≠ .inl i.val → j ≠ .inr i → z j = 0 := by
    intro j hf hb
    by_contra hj
    have h := hs hj
    simp [twoCycle, hf, hb] at h
  have he : z = z (.inl i.val) • Pi.single (.inl i.val) 1 +
      z (.inr i) • Pi.single (.inr i) 1 := by
    ext j
    by_cases hf : j = .inl i.val
    · subst j
      simp
    · by_cases hb : j = .inr i
      · subst j
        simp
      · simp [hf, hb, hzoff j hf hb]
  have hmul : (z (.inl i.val) - z (.inr i)) • (fun k => N k i.val) = 0 := by
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hz
    change z (.inl i.val) • (fun k => N k i.val) +
      z (.inr i) • (-(fun k => N k i.val)) = 0 at hz
    rw [sub_smul, sub_eq_add_neg]
    simpa only [smul_neg] using hz
  have heq : z (.inl i.val) = z (.inr i) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hmul).resolve_right hcol)
  have hzcycle : z = z (.inl i.val) • twoCycle rev i := by
    rw [twoCycle_eq_single, smul_add]
    simpa only [heq] using he
  refine ⟨z (.inl i.val) / a, ?_⟩
  rw [smul_smul, div_mul_cancel₀ _ ha.ne', ← hzcycle]

private theorem elementary_pair_futile {m q : ℕ} (N : Matrix (Fin m) (Fin q) ℝ)
    (rev : Finset (Fin q)) (w : SplitReaction rev → ℝ)
    (hw : IsElementaryMode (fluxCone (splitMatrix N rev) Set.univ) w)
    (i : {i : Fin q // i ∈ rev}) (hf : w (.inl i.val) ≠ 0) (hb : w (.inr i) ≠ 0) :
    IsFutileTwoCycle N rev w := by
  classical
  have hfp : 0 < w (.inl i.val) :=
    lt_of_le_of_ne (hw.1.2 _ (Set.mem_univ _)) (Ne.symm hf)
  have hs : Function.support (twoCycle rev i) ⊆ Function.support w := by
    intro j hj
    by_cases hjf : j = .inl i.val
    · simpa [hjf] using hf
    · by_cases hjb : j = .inr i
      · simpa [hjb] using hb
      · simp [twoCycle, hjf, hjb] at hj
  obtain ⟨a, he⟩ := elementary_kernel_proportional (splitMatrix N rev) Set.univ w
    (twoCycle rev i) hw (twoCycle_mem N rev i).1 hs
  have ha : 0 < a := by
    have h := congrFun he (.inl i.val)
    simp only [twoCycle, true_or, ite_true, Pi.smul_apply, smul_eq_mul] at h
    nlinarith
  have hwe : w = a⁻¹ • twoCycle rev i := by
    rw [he, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  refine ⟨i, ?_, a⁻¹, inv_pos.mpr ha, hwe⟩
  intro hcol
  have hsingle : splitMatrix N rev *ᵥ Pi.single (.inl i.val) 1 = 0 := by
    rw [Matrix.mulVec_single_one]
    exact hcol
  have hss : Function.support (Pi.single (.inl i.val) (1 : ℝ)) ⊆ Function.support w := by
    intro j hj
    by_cases h : j = .inl i.val
    · simpa [h] using hf
    · simp [h] at hj
  obtain ⟨b, hbe⟩ := elementary_kernel_proportional (splitMatrix N rev) Set.univ w
    (Pi.single (.inl i.val) 1) hw hsingle hss
  have hb0 : b = 0 := by
    have h : 0 = b * w (.inr i) := by simpa using congrFun hbe (.inr i)
    exact (mul_eq_zero.mp h.symm).resolve_right hb
  have h := congrFun hbe (.inl i.val)
  simp [hb0] at h

/-- Splitting a finite real metabolic network makes its steady-state flux cone salient
(pointed in the usual geometric terminology). Its elementary modes are exactly its extreme
rays, and exactly the union of reconfigured original elementary modes and positive multiples
of futile forward/backward two-cycles with nonzero stoichiometric columns. Original elementary
modes are recovered precisely by discarding those cycles and mapping the remaining extreme
rays back. The irreversible-network lemma is included as the specialization `rev = ∅`.

Elementary modes and ray representatives are nonzero. Reconfiguration uses `max(v_i, 0)` and
`max(-v_i, 0)`; ray scaling is positive, so opposite reversible directions stay distinct.
Zero columns are allowed: the two-cycle of a reversible zero column is excluded because each
copy alone is a feasible flux with smaller support. No assumption of nonzero columns is imposed.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, Lemma 1 and Theorem 1
(proofs in Methods), https://doi.org/10.1186/1471-2105-5-175. -/
public theorem elementaryModes_split_iff (m q : ℕ)
    (N : Matrix (Fin m) (Fin q) ℝ) (rev : Finset (Fin q)) :
    let P := fluxCone N {i | i ∉ rev}
    let P' := fluxCone (splitMatrix N rev) Set.univ
    (P' : ConvexCone ℝ (SplitReaction rev → ℝ)).Salient ∧
    (rev = ∅ → ∀ v : Fin q → ℝ, IsElementaryMode P v ↔ IsExtremeRay P v) ∧
    (∀ w : SplitReaction rev → ℝ, IsElementaryMode P' w ↔ IsExtremeRay P' w) ∧
    (∀ w : SplitReaction rev → ℝ,
      IsElementaryMode P' w ↔
        (∃ v : Fin q → ℝ, IsElementaryMode P v ∧ w = reconfigure rev v) ∨
          IsFutileTwoCycle N rev w) ∧
    (∀ v : Fin q → ℝ,
      IsElementaryMode P v ↔
        ∃ w : SplitReaction rev → ℝ, IsExtremeRay P' w ∧
          ¬ IsFutileTwoCycle N rev w ∧ mapBack rev w = v)
    := by
  dsimp only
  have hclass : ∀ w : SplitReaction rev → ℝ,
      IsElementaryMode (fluxCone (splitMatrix N rev) Set.univ) w ↔
        (∃ v : Fin q → ℝ, IsElementaryMode (fluxCone N {i | i ∉ rev}) v ∧
          w = reconfigure rev v) ∨ IsFutileTwoCycle N rev w := by
    intro w
    constructor
    · intro hw
      by_cases hd : ∀ i : {i : Fin q // i ∈ rev},
          w (.inl i.val) = 0 ∨ w (.inr i) = 0
      · have he := reconfigure_mapBack_disjoint rev w
          (fun j => hw.1.2 j (Set.mem_univ j)) hd
        refine Or.inl ⟨mapBack rev w, ?_, he.symm⟩
        apply (reconfigure_elementary_iff N rev _).mp
        rwa [he]
      · obtain ⟨i, hi⟩ := not_forall.mp hd
        exact Or.inr (elementary_pair_futile N rev w hw i
          (fun hf => hi (Or.inl hf)) (fun hb => hi (Or.inr hb)))
    · rintro (⟨v, hv, rfl⟩ | hw)
      · exact (reconfigure_elementary_iff N rev v).mpr hv
      · exact futile_elementary N rev w hw
  refine ⟨?_, ?_, fun w => irreversible_iff_extreme (splitMatrix N rev) w, hclass, ?_⟩
  · intro w hw hnz hneg
    apply hnz
    ext j
    have hp := hw.2 j (Set.mem_univ j)
    have hn := hneg.2 j (Set.mem_univ j)
    change 0 ≤ -w j at hn
    change w j = 0
    linarith
  · intro h v
    subst rev
    simpa using irreversible_iff_extreme N v
  · intro v
    constructor
    · intro hv
      refine ⟨reconfigure rev v,
        (irreversible_iff_extreme (splitMatrix N rev) _).mp
          ((reconfigure_elementary_iff N rev v).mpr hv),
        reconfigure_not_futile N rev v, mapBack_reconfigure rev v⟩
    · rintro ⟨w, hw, hn, he⟩
      have hem := (irreversible_iff_extreme (splitMatrix N rev) w).mpr hw
      rcases (hclass w).mp hem with ⟨u, hu, hwu⟩ | hc
      · rw [hwu, mapBack_reconfigure] at he
        exact he ▸ hu
      · exact False.elim (hn hc)

/-! ### The support of an elementary mode determines it -/

/-- Extend a vector on the support of `e` by zero. -/
private noncomputable def extendBySupport {R : Type*} (e : R → ℝ) (x : {i // e i ≠ 0} → ℝ) :
    R → ℝ :=
  fun i => if h : e i ≠ 0 then x ⟨i, h⟩ else 0

private theorem extendBySupport_support {R : Type*} (e : R → ℝ) (x : {i // e i ≠ 0} → ℝ) :
    Function.support (extendBySupport e x) ⊆ Function.support e := by
  intro i hi
  by_contra h
  apply hi
  simp only [Function.mem_support, ne_eq, not_not] at h
  simp [extendBySupport, h]

private theorem submatrix_mulVec_eq {M R : Type*} [Fintype R] (N : Matrix M R ℝ) (e : R → ℝ)
    (x : {i // e i ≠ 0} → ℝ) :
    N.submatrix id (Subtype.val : {i // e i ≠ 0} → R) *ᵥ x = N *ᵥ extendBySupport e x := by
  classical
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => e i ≠ 0)]
  have h0 : ∑ i : {i // ¬ e i ≠ 0}, N k i * extendBySupport e x i = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [extendBySupport, i.2]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extendBySupport, i.2]

private theorem extendBySupport_restrict {R : Type*} (e : R → ℝ) :
    extendBySupport e (fun i => e i.1) = e := by
  funext i
  by_cases h : e i = 0 <;> simp [extendBySupport, h]

/-- **The support of an elementary mode determines it up to scaling.** Let `N` be the
stoichiometric matrix (metabolites `M`, reactions `R`, both finite) of a network in which every
reaction is irreversible, so that its flux cone is `{v | N v = 0, v ≥ 0}`, and let `e` be an
elementary mode, with support `R(e) = {i | eᵢ ≠ 0}`. Write `N_{R(e)}` for the submatrix of the
columns of `N` in `R(e)`. Then:

* the solutions `x ∈ ℝ^{R(e)}` of `N_{R(e)} x = 0` are the multiples of the restriction of `e` to
  `R(e)`, so this solution space has dimension `1`;
* every elementary mode `e'` with the same support as `e` is `a • e` for some `a > 0`;
* `|R(e)| ≤ rank N + 1 ≤ |M| + 1`.

Reversible reactions are handled by splitting them into two irreversible ones
(`elementaryModes_split_iff`); the rank criterion for extreme rays of a general pointed polyhedral
cone, from which the source derives these facts, is
`MetaMathlibExt.hull_singleton_isFaceOf_dual_range_iff_rank`.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, "The binary approach", Eq. (14)
and the consequence of Lemma 2 that follows it, and "Minimal number of zeros in extreme rays",
Eq. (15) (`|R(e)| ≤ m + 1`), https://doi.org/10.1186/1471-2105-5-175; derived here: that the
factor is positive, the bound `rank N + 1`, and the proofs, which use support-minimality directly
instead of Lemma 2. -/
public theorem elementaryMode_determined_by_support {M R : Type*} [Fintype M] [Fintype R]
    (N : Matrix M R ℝ) {e : R → ℝ} (he : IsElementaryMode (fluxCone N Set.univ) e) :
    LinearMap.ker (N.submatrix id (Subtype.val : {i // e i ≠ 0} → R)).mulVecLin =
        Submodule.span ℝ {fun i => e i.1} ∧
      Module.finrank ℝ
          (LinearMap.ker (N.submatrix id (Subtype.val : {i // e i ≠ 0} → R)).mulVecLin) = 1 ∧
      (∀ e' : R → ℝ, IsElementaryMode (fluxCone N Set.univ) e' →
          Function.support e' = Function.support e → ∃ a : ℝ, 0 < a ∧ e' = a • e) ∧
      Fintype.card {i // e i ≠ 0} ≤ N.rank + 1 ∧ N.rank + 1 ≤ Fintype.card M + 1 := by
  set NR := N.submatrix id (Subtype.val : {i // e i ≠ 0} → R) with hNR
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i ≠ 0 := by
    by_contra h
    apply he.2.1
    funext i
    simpa using not_exists.mp h i
  have hker : LinearMap.ker NR.mulVecLin = Submodule.span ℝ {fun i => e i.1} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hNR, submatrix_mulVec_eq] at hx
      obtain ⟨a, ha⟩ := elementary_kernel_proportional N Set.univ e (extendBySupport e x) he hx
        (extendBySupport_support e x)
      refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
      funext j
      have := congrFun ha j.1
      simp only [extendBySupport, j.2, ne_eq, not_false_eq_true, dite_true, Pi.smul_apply,
        smul_eq_mul] at this
      simp [this]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply, hNR,
        submatrix_mulVec_eq, extendBySupport_restrict]
      exact he.1.1
  have hne : (fun i : {i // e i ≠ 0} => e i.1) ≠ 0 := by
    intro h
    exact hi₀ (congrFun h ⟨i₀, hi₀⟩)
  have hdim : Module.finrank ℝ (LinearMap.ker NR.mulVecLin) = 1 := by
    rw [hker]
    exact finrank_span_singleton hne
  refine ⟨hker, hdim, ?_, ?_, ?_⟩
  · intro e' he' hs
    obtain ⟨a, ha⟩ := elementary_kernel_proportional N Set.univ e e' he he'.1.1 hs.le
    refine ⟨a, ?_, ha⟩
    have hpos : 0 < e i₀ := lt_of_le_of_ne (he.1.2 i₀ (Set.mem_univ _)) (Ne.symm hi₀)
    have hi₀' : e' i₀ ≠ 0 := by
      have : i₀ ∈ Function.support e' := hs ▸ hi₀
      exact this
    have hpos' : 0 < e' i₀ := lt_of_le_of_ne (he'.1.2 i₀ (Set.mem_univ _)) (Ne.symm hi₀')
    have h := congrFun ha i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h] at hpos'
    exact pos_of_mul_pos_left hpos' hpos.le
  · have hnull := LinearMap.finrank_range_add_finrank_ker NR.mulVecLin
    rw [hdim, Module.finrank_fintype_fun_eq_card] at hnull
    have hle : NR.rank ≤ N.rank := Matrix.rank_submatrix_le N id Subtype.val
    have hrank : NR.rank = Module.finrank ℝ (LinearMap.range NR.mulVecLin) := rfl
    omega
  · have := Matrix.rank_le_card_height N
    omega

end WantedExt.Biology.ElementaryModesWanted
