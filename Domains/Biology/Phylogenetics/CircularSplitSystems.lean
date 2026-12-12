/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Anchored splits and circular split systems

The parameter `n` denotes the number of taxa other than the distinguished taxon `0`;
thus the polygon has `n + 1` sides. A split is represented by its side not containing
`0`, using the same convention as the existing tree-space model.

Source: S. L. Devadoss and S. Petti, *A Space of Phylogenetic Networks*,
<https://doi.org/10.1137/16M1103129>, §§2–4; <https://arxiv.org/abs/1607.06978v1>.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.CircularSplitNetworks

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick)

/-- An unordered bipartition into nonempty parts, stored as the side avoiding taxon `0`.

Derived here: choosing the side away from `0` removes the exchange of the two parts.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.1. -/
abbrev Split (n : ℕ) := {s : Finset (Fin (n + 1)) // 0 ∉ s ∧ s.Nonempty}

/-- A split with at least two leaves on each side; its stored side avoids taxon `0`.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2, equation (3.1). -/
abbrev InternalSplit (n : ℕ) := {s : Finset (Fin (n + 1)) // IsThick n s}

/-- A circular order with a chosen starting position and direction, encoded by a permutation.
Rotating or reflecting the order does not change the circular split systems it supports.

Derived here: this presentation retains redundant choices rather than choosing a canonical one.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§2.2 and 3.2. -/
abbrev CircularOrder (n : ℕ) := Equiv.Perm (Fin (n + 1))

/-- The labels of the sides in the linear window `[i,j]` of a presented circular order.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2. -/
def window {n : ℕ} (π : CircularOrder n) (i j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.Icc i j).map π.toEmbedding

/-- A displayed split is a window or the complement of one. Taking the complement
accounts for arcs that wrap past the starting position and the anchored side convention.

Derived here: one of the two arcs always has a nonwrapping representation.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2. -/
def Displays {n : ℕ} (π : CircularOrder n) (s : Finset (Fin (n + 1))) : Prop :=
  ∃ i j, s = window π i j ∨ s = (window π i j)ᶜ

/-- A finite internal split system is circular when one order displays all its splits.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2. -/
def IsCircular {n : ℕ} (S : Finset (InternalSplit n)) : Prop :=
  ∃ π : CircularOrder n, ∀ s ∈ S, Displays π s.val

/-- Circularity is preserved upon deleting splits.

Derived here: the original order still displays every retained split.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§2.2 and 3.2. -/
theorem IsCircular.mono {n : ℕ} {S T : Finset (InternalSplit n)}
    (hT : IsCircular T) (hST : S ⊆ T) : IsCircular S := by
  obtain ⟨π, hπ⟩ := hT
  exact ⟨π, fun s hs => hπ s (hST hs)⟩

private theorem mem_window {n : ℕ} (π : CircularOrder n) (i j x : Fin (n + 1)) :
    x ∈ window π i j ↔ i ≤ π.symm x ∧ π.symm x ≤ j := by
  simp [window]

private theorem displays_of_convex_positions {n : ℕ} (π : CircularOrder n)
    {s : Finset (Fin (n + 1))} (hs : s.Nonempty)
    (h : ∀ i j k, i ≤ j → j ≤ k → π i ∈ s → π k ∈ s → π j ∈ s) : Displays π s := by
  let P := Finset.univ.filter fun i => π i ∈ s
  have hP : P.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨π.symm x, by simpa [P] using hx⟩
  let l := P.min' hP
  let u := P.max' hP
  have hl : π l ∈ s := (Finset.mem_filter.mp (P.min'_mem hP)).2
  have hu : π u ∈ s := (Finset.mem_filter.mp (P.max'_mem hP)).2
  refine ⟨l, u, Or.inl ?_⟩
  ext x
  rw [mem_window]
  constructor
  · intro hx
    have hp : π.symm x ∈ P := by simpa [P] using hx
    exact ⟨P.min'_le _ hp, P.le_max' _ hp⟩
  · rintro ⟨ha, hb⟩
    simpa only [Equiv.apply_symm_apply] using h l (π.symm x) u ha hb hl hu

/-- Any two nonempty split sides can be made consecutive in one circular order.

Derived here by sorting the four membership blocks in order
`A∖B`, `A∩B`, `B∖A`, and the labels in neither side. Empty blocks are permitted.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7 and Corollary 8. -/
theorem exists_order_displays_pair {n : ℕ} {A B : Finset (Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) : ∃ π : CircularOrder n, Displays π A ∧ Displays π B := by
  classical
  let block (x : Fin (n + 1)) : ℕ := if x ∈ A then (if x ∈ B then 1 else 0)
    else (if x ∈ B then 2 else 3)
  let key (x : Fin (n + 1)) : ℕ := block x * (n + 1) + x.val
  have hblock {x y} (h : key x ≤ key y) : block x ≤ block y := by
    by_contra hn
    have step : block y + 1 ≤ block x := by omega
    have h₁ : key y < (block y + 1) * (n + 1) := by
      dsimp [key]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_lt_add_left y.isLt _
    have h₂ : (block y + 1) * (n + 1) ≤ key x :=
      (Nat.mul_le_mul_right _ step).trans (Nat.le_add_right _ _)
    exact (not_lt_of_ge h) (h₁.trans_le h₂)
  have hinj : Function.Injective key := by
    intro x y h
    have hxy := le_antisymm (hblock h.le) (hblock h.ge)
    apply Fin.ext
    change block x * (n + 1) + x.val = block y * (n + 1) + y.val at h
    rw [hxy] at h
    exact Nat.add_left_cancel h
  let T := ULift.{0} (Fin (n + 1))
  let _ : LinearOrder T := LinearOrder.lift' (fun v : T => key v.down) (fun a b h => by
    cases a
    cases b
    congr
    exact hinj h)
  let e := Finset.orderIsoOfFin (Finset.univ : Finset T) (k := n + 1) (by
    rw [Finset.card_univ]
    change Fintype.card (ULift (Fin (n + 1))) = n + 1
    rw [Fintype.card_ulift, Fintype.card_fin])
  let f : ↥(Finset.univ : Finset T) ≃ Fin (n + 1) :=
    ⟨fun x => x.val.down, fun x => ⟨⟨x⟩, Finset.mem_univ _⟩, fun x => by cases x; rfl, fun _ => rfl⟩
  let π : CircularOrder n := e.toEquiv.trans f
  have hmono {i j} (h : i ≤ j) : block (π i) ≤ block (π j) := by
    have hh := e.map_rel_iff.mpr h
    change key ((e i).val.down) ≤ key ((e j).val.down) at hh
    exact hblock hh
  have hA' (x) : x ∈ A ↔ block x ≤ 1 := by
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [block, a, b]
  have hB' (x) : x ∈ B ↔ 1 ≤ block x ∧ block x ≤ 2 := by
    by_cases a : x ∈ A <;> by_cases b : x ∈ B <;> simp [block, a, b]
  refine ⟨π, displays_of_convex_positions π hA ?_, displays_of_convex_positions π hB ?_⟩
  · intro _ _ _ _ hj _ hk
    exact (hA' _).mpr ((hmono hj).trans ((hA' _).mp hk))
  · intro _ _ _ hi hj ha hb
    exact (hB' _).mpr ⟨((hB' _).mp ha).1.trans (hmono hi), (hmono hj).trans ((hB' _).mp hb).2⟩

/-- Two dissimilarities across four cyclically ordered labels cannot exceed the sum
across the two diagonals, in each of the two pairings of opposite sides.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 2. -/
def IsKalmanson {n : ℕ} (π : CircularOrder n) (d : Fin (n + 1) → Fin (n + 1) → ℝ) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    d (π i) (π j) + d (π k) (π l) ≤ d (π i) (π k) + d (π j) (π l) ∧
    d (π i) (π l) + d (π j) (π k) ≤ d (π i) (π k) + d (π j) (π l)

/-- A split contributes one to the distance between labels on different sides and
zero on the same side.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2 after Theorem 2. -/
def cutDistance {n : ℕ} (s : Finset (Fin (n + 1))) (x y : Fin (n + 1)) : ℝ :=
  if (x ∈ s ↔ y ∈ s) then 0 else 1

/-- The weighted distance sums the weights of the splits separating two labels.
This distance includes trivial splits, unlike the internal-coordinate network cone.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2 after Theorem 2. -/
noncomputable def splitDistance {n : ℕ} (w : Split n → ℝ) (x y : Fin (n + 1)) : ℝ := by
  classical
  letI := Fintype.ofFinite (Split n)
  exact ∑ s : Split n, w s * cutDistance s.val x y

/-- The nonnegative weighted distance of any split system satisfies the triangle inequality.

Derived here by summing the elementary triangle inequalities of the cuts. Thus the
metric hypothesis in circular decomposition cannot be replaced by mere nonnegativity
and symmetry, even if both Kalmanson inequalities are imposed.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2 after Theorem 2. -/
theorem splitDistance_triangle {n : ℕ} {w : Split n → ℝ} (hw : ∀ s, 0 ≤ w s)
    (x y z : Fin (n + 1)) : splitDistance w x z ≤ splitDistance w x y + splitDistance w y z := by
  classical
  unfold splitDistance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw s)
  by_cases hx : x ∈ s.val <;> by_cases hy : y ∈ s.val <;> by_cases hz : z ∈ s.val <;>
    norm_num [cutDistance, hx, hy, hz]

private theorem window_convex {n : ℕ} (π : CircularOrder n) (a b i j k : Fin (n + 1))
    (hij : i ≤ j) (hjk : j ≤ k) (hi : π i ∈ window π a b) (hk : π k ∈ window π a b) :
    π j ∈ window π a b := by
  simp only [mem_window, Equiv.symm_apply_apply] at hi hk ⊢
  exact ⟨hi.1.trans hij, hjk.trans hk.2⟩

/-- The cut distance of a displayed split satisfies both Kalmanson inequalities.

Derived here: an interval and its complement both rule out alternating membership
of the four positions, the only pattern that violates either inequality.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 2. -/
theorem cutDistance_isKalmanson {n : ℕ} {π : CircularOrder n} {s : Finset (Fin (n + 1))}
    (hs : Displays π s) : IsKalmanson π (cutDistance s) := by
  intro i j k l hij hjk hkl
  have alt₁ : ¬ (π i ∈ s ∧ π j ∉ s ∧ π k ∈ s ∧ π l ∉ s) := by
    rintro ⟨hi, hj, hk, hl⟩
    obtain ⟨a, b, rfl | rfl⟩ := hs
    · exact hj (window_convex π a b i j k hij.le hjk.le hi hk)
    · simp only [Finset.mem_compl, not_not] at hi hj hk hl
      exact hk (window_convex π a b j k l hjk.le hkl.le hj hl)
  have alt₂ : ¬ (π i ∉ s ∧ π j ∈ s ∧ π k ∉ s ∧ π l ∈ s) := by
    rintro ⟨hi, hj, hk, hl⟩
    obtain ⟨a, b, rfl | rfl⟩ := hs
    · exact hk (window_convex π a b j k l hjk.le hkl.le hj hl)
    · simp only [Finset.mem_compl, not_not] at hi hj hk hl
      exact hj (window_convex π a b i j k hij.le hjk.le hi hk)
  by_cases hi : π i ∈ s <;> by_cases hj : π j ∈ s <;>
    by_cases hk : π k ∈ s <;> by_cases hl : π l ∈ s
  all_goals
    first
    | exact (alt₁ ⟨hi, hj, hk, hl⟩).elim
    | exact (alt₂ ⟨hi, hj, hk, hl⟩).elim
    | norm_num [cutDistance, hi, hj, hk, hl]

/-- A nonnegative weighted sum on the displayed splits is Kalmanson in the same order.

Derived here by summing the two inequalities for each cut; any cut not displayed
has weight zero.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 2. -/
theorem splitDistance_isKalmanson {n : ℕ} (π : CircularOrder n) (w : Split n → ℝ)
    (hw : ∀ s, 0 ≤ w s ∧ (0 < w s → Displays π s.val)) : IsKalmanson π (splitDistance w) := by
  classical
  intro i j k l hij hjk hkl
  have hcut (s : Split n) :
      w s * (cutDistance s.val (π i) (π j) + cutDistance s.val (π k) (π l)) ≤
          w s * (cutDistance s.val (π i) (π k) + cutDistance s.val (π j) (π l)) ∧
      w s * (cutDistance s.val (π i) (π l) + cutDistance s.val (π j) (π k)) ≤
          w s * (cutDistance s.val (π i) (π k) + cutDistance s.val (π j) (π l)) := by
    by_cases h : 0 < w s
    · have hK := cutDistance_isKalmanson ((hw s).2 h) i j k l hij hjk hkl
      exact ⟨mul_le_mul_of_nonneg_left hK.1 (hw s).1, mul_le_mul_of_nonneg_left hK.2 (hw s).1⟩
    · have h₀ : w s = 0 := le_antisymm (le_of_not_gt h) (hw s).1
      simp [h₀]
  unfold splitDistance
  constructor
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => by simpa only [mul_add] using (hcut s).1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => by simpa only [mul_add] using (hcut s).2

/-- Among four labels, take distance one from label zero to any other label and four
between distinct nonzero labels. This is symmetric, nonnegative and Kalmanson, but
violates the triangle inequality and cannot be realized with nonnegative split weights.

Derived here to distinguish the metric reading of Theorem 2 from its bare
nonnegative symmetric matrix wording.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §2.2 and Theorem 2. -/
theorem kalmanson_nonmetric_example :
    ∃ d : Fin 4 → Fin 4 → ℝ, (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y ∧ d x y = d y x) ∧
      IsKalmanson (Equiv.refl (Fin 4)) d ∧
      ¬ ∃ w : Split 3 → ℝ, (∀ s, 0 ≤ w s) ∧ d = splitDistance w := by
  let d : Fin 4 → Fin 4 → ℝ := fun x y =>
    if x = y then 0 else if x = 0 ∨ y = 0 then 1 else 4
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [d]
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp [d]
    · by_cases hz : x = 0 ∨ y = 0
      · have hz' : y = 0 ∨ x = 0 := or_comm.mp hz
        norm_num [d, ite_eq_right hxy, ite_eq_right (Ne.symm hxy), hz, hz']
      · have hz' : ¬ (y = 0 ∨ x = 0) := fun h => hz (or_comm.mp h)
        norm_num [d, ite_eq_right hxy, ite_eq_right (Ne.symm hxy), hz, hz']
  · intro i j k l hij hjk hkl
    have hi : i = 0 := Fin.ext (show i.val = 0 by omega)
    have hj : j = 1 := Fin.ext (show j.val = 1 by omega)
    have hk : k = 2 := Fin.ext (show k.val = 2 by omega)
    have hl : l = 3 := Fin.ext (show l.val = 3 by omega)
    subst i j k l
    norm_num [d]
  · rintro ⟨w, hw, heq⟩
    have ht := splitDistance_triangle hw (1 : Fin 4) (0 : Fin 4) (2 : Fin 4)
    rw [← heq] at ht
    norm_num [d] at ht

/-- With three taxa there are no nontrivial splits: any side not containing the anchor
has at most two labels, and the two sides cannot both have at least two labels.

Derived here from the cardinality inequalities for a thick split.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2, equation (3.1). -/
theorem isEmpty_internalSplit_three : IsEmpty (InternalSplit 2) := by
  constructor
  rintro ⟨s, h⟩
  change 0 ∉ s ∧ 2 ≤ s.card ∧ s.card + 2 ≤ 3 at h
  omega

/-- The number `δ` of internal split coordinates for `n+1` taxa.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, equation (3.1). -/
def splitCount (n : ℕ) : ℕ := 2 ^ n - (n + 1) - 1

/-- The number of diagonals of an `(n+1)`-gon.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2. -/
def diagonalCount (n : ℕ) : ℕ := (n + 1) * (n - 2) / 2

/-- There are `2^n-(n+1)-1` nontrivial splits of the `n+1` labels when `n ≥ 2`.

Derived here by enumerating the anchor-free side: discard the empty side, each
of its `n` singletons, and the whole anchor-free set.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, equation (3.1). -/
theorem card_internalSplit (n : ℕ) (hn : 2 ≤ n) : Nat.card (InternalSplit n) = splitCount n := by
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.erase 0
  let singles : Finset (Finset (Fin (n + 1))) := A.image fun x => {x}
  let excluded := insert A (insert ∅ singles)
  have hA : A.card = n := by simp [A]
  have hs (s : Finset (Fin (n + 1))) : s ⊆ A ↔ (0 : Fin (n + 1)) ∉ s := by
    constructor
    · intro h hz
      simpa [A] using h hz
    · intro hz x hx
      exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hx), Finset.mem_univ _⟩
  have hsingle (s : Finset (Fin (n + 1))) : s ∈ singles ↔ ∃ x ∈ A, s = {x} := by
    simp only [singles, Finset.mem_image, eq_comm]
  have hExcluded : excluded ⊆ A.powerset := by
    intro s h
    rw [Finset.mem_powerset]
    simp only [excluded, Finset.mem_insert, hsingle] at h
    rcases h with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Finset.Subset.rfl
    · exact Finset.empty_subset _
    · exact Finset.singleton_subset_iff.mpr hx
  have hEmpty : (∅ : Finset (Fin (n + 1))) ∉ singles := by
    rw [hsingle]
    rintro ⟨x, _, hx⟩
    have h := congrArg Finset.card hx
    simp at h
  have hAll : A ∉ insert ∅ singles := by
    simp only [Finset.mem_insert, hsingle]
    rintro (h | ⟨x, _, h⟩)
    all_goals
      have h := congrArg Finset.card h
      simp only [hA, Finset.card_empty, Finset.card_singleton] at h
      omega
  have hCardExcluded : excluded.card = n + 1 + 1 := by
    unfold excluded
    rw [Finset.card_insert_of_notMem hAll, Finset.card_insert_of_notMem hEmpty]
    change (A.image (fun x => ({x} : Finset (Fin (n + 1))))).card + 1 + 1 = _
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, hA]
  have hm (s : Finset (Fin (n + 1))) : s ∈ A.powerset \ excluded ↔ IsThick n s := by
    simp only [Finset.mem_sdiff, Finset.mem_powerset, excluded, Finset.mem_insert, hsingle]
    constructor
    · rintro ⟨hsub, hex⟩
      have hlt : s.card < A.card :=
        Finset.card_lt_card (lt_of_le_of_ne hsub (fun h => hex (.inl h)))
      have h0 : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (fun h => hex (.inr (.inl h))))
      have h1 : s.card ≠ 1 := by
        intro h
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
        exact hex (.inr (.inr ⟨x, hsub (by simp [hx]), hx⟩))
      rw [hA] at hlt
      exact ⟨(hs s).mp hsub, by omega, by omega⟩
    · rintro ⟨h0, hcard, hcomp⟩
      refine ⟨(hs s).mpr h0, ?_⟩
      rintro (h | h | ⟨x, _, h⟩)
      all_goals
        have h := congrArg Finset.card h
        simp only [hA, Finset.card_empty, Finset.card_singleton] at h
        omega
  let e : InternalSplit n ≃ {s // s ∈ A.powerset \ excluded} :=
    Equiv.subtypeEquivRight fun s => (hm s).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_sdiff_of_subset hExcluded, Finset.card_powerset, hA, hCardExcluded]
  unfold splitCount
  omega

end Domains.Biology.Phylogenetics.CircularSplitNetworks
