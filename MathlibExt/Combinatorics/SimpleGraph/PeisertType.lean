/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import MathlibExt.Algebra.Group.Indicator

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

/-!
# Maximum cliques in Peisert-type graphs

Asgarli, Goryainov, Lin and Yip, *The EKR-module property of pseudo-Paley graphs of square
order*, arXiv:2201.03100v2, Theorem 1.3.

The proof is promoted from this repository's FormalizedPapers formalization in
`FormalizedPapers.Combinatorics.AsgarliEtAl2022.PeisertTypeGraphs.Main`.

The graph is the additive Cayley graph whose connection set is a union of multiplicative
cosets of the embedded units of the base field. The characteristic vector of any maximum
clique belongs to the rational span of the characteristic vectors of the affine lines in
the selected directions.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace SimpleGraph

/-- The connection set for a Peisert-type graph with directions `c` is the union of the cosets
`c i * Kˣ`, using the image of `Kˣ` in `L`. The index family may repeat directions. -/
def peisertTypeConnectionSet
    (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) : Set L :=
  ⋃ i, Set.range (fun t : Kˣ => (c i : L) * algebraMap K L (t : K))

/-- An element is in the Peisert-type connection set exactly when it is a representative
times a nonzero scalar from the base field. -/
theorem mem_peisertTypeConnectionSet
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} {c : Fin m → Lˣ} {x : L} :
    x ∈ peisertTypeConnectionSet K c ↔
      ∃ (i : Fin m) (t : Kˣ), x = (c i : L) * algebraMap K L (t : K) := by
  simp only [peisertTypeConnectionSet, Set.mem_iUnion, Set.mem_range, eq_comm]

private lemma connection_mul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) {x : L}
    (hx : x ∈ peisertTypeConnectionSet K c) (t : Kˣ) :
    x * algebraMap K L (t : K) ∈ peisertTypeConnectionSet K c := by
  rcases mem_peisertTypeConnectionSet.mp hx with ⟨i, u, rfl⟩
  exact mem_peisertTypeConnectionSet.mpr ⟨i, u * t, by simp [map_mul, mul_assoc]⟩

private lemma connection_mul_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) (x : L) (t : Kˣ) :
    x * algebraMap K L (t : K) ∈ peisertTypeConnectionSet K c ↔
      x ∈ peisertTypeConnectionSet K c := by
  constructor
  · intro h
    have hh := connection_mul c h t⁻¹
    simpa [mul_assoc, ← map_mul] using hh
  · intro h
    exact connection_mul c h t

private lemma connection_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) {x : L}
    (hx : x ∈ peisertTypeConnectionSet K c) : x ≠ 0 := by
  obtain ⟨i, t, rfl⟩ := mem_peisertTypeConnectionSet.mp hx
  apply mul_ne_zero (c i).ne_zero
  intro ht
  exact t.ne_zero ((algebraMap K L).injective (ht.trans (map_zero _).symm))

private lemma connection_neg_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) (x : L) :
    -x ∈ peisertTypeConnectionSet K c ↔ x ∈ peisertTypeConnectionSet K c := by
  simpa using connection_mul_iff c x (Units.mk0 (-1 : K) (neg_ne_zero.mpr one_ne_zero))

/-- The Peisert-type connection set contains only nonzero elements. -/
@[simp]
theorem zero_notMem_peisertTypeConnectionSet
    (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) :
    0 ∉ peisertTypeConnectionSet K c :=
  fun h => connection_ne_zero c h rfl

/-- Two vertices of the additive Cayley graph for the selected directions are adjacent exactly
when their difference belongs to the Peisert-type connection set. -/
theorem addCayley_peisertTypeConnectionSet_adj
    (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) {x y : L} :
    (addCayley (peisertTypeConnectionSet K c)).Adj x y ↔
      x - y ∈ peisertTypeConnectionSet K c := by
  constructor
  · intro h
    rcases ((addCayley_adj _ x y).mp h).2 with h | h
    · rw [show x - y = -(-x + y) by ring, connection_neg_iff]
      exact h
    · simpa only [sub_eq_add_neg, add_comm] using h
  · intro h
    refine (addCayley_adj _ x y).mpr ⟨sub_ne_zero.mp (connection_ne_zero c h), Or.inr ?_⟩
    simpa only [sub_eq_add_neg, add_comm] using h

private lemma sum_pred_card {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (hf : Function.Injective f) (P : J → Prop) [DecidablePred P]
    (hP : ∀ j, P j ↔ ∃ i, f i = j) :
    (∑ j : J, if P j then (1 : ℚ) else 0) = Fintype.card I := by
  classical
  have hs : Finset.univ.filter P = Finset.univ.image f := by
    ext j
    simp [hP]
  calc
    (∑ j : J, if P j then (1 : ℚ) else 0) =
        ∑ j ∈ Finset.univ.filter P, (1 : ℚ) := by
      rw [Finset.sum_filter]
    _ = Fintype.card I := by
      rw [hs]
      simp [Finset.card_image_of_injective _ hf]

/-- Membership in the `K`-line through `b` and `a + b` is membership in the affine image `a K + b`. -/
private lemma mem_line_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b x : L) :
    x ∈ (line[K, b, a + b] : Set L) ↔ ∃ t : K, x = a * algebraMap K L t + b := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_right, Algebra.smul_def]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ring⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by ring⟩

private lemma line_mul_scalar
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b : L) (t : Kˣ) :
    (line[K, b, a * algebraMap K L (t : K) + b] : Set L) = (line[K, b, a + b] : Set L) := by
  ext x
  rw [mem_line_iff, mem_line_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(t : K) * u, by simpa [map_mul, mul_assoc] using hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨(t⁻¹ : Kˣ) * u, ?_⟩
    simpa [map_mul, mul_assoc, ← map_mul] using hu

private lemma missing_direction
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    {m : ℕ} (c : Fin m → Lˣ)
    (hm : m ≤ Fintype.card K)
    (hcard : Fintype.card L = Fintype.card K ^ 2) :
    ∃ a : Lˣ, (a : L) ∉ peisertTypeConnectionSet K c := by
  classical
  let g : Fin m × Kˣ → Lˣ := fun z =>
    c z.1 * Units.map (algebraMap K L).toMonoidHom z.2
  have hns : ¬ Function.Surjective g := by
    intro hg
    have hle := Fintype.card_le_of_surjective g hg
    have hq : Fintype.card K > 1 := Fintype.one_lt_card
    have hsub : Fintype.card K - 1 + 1 = Fintype.card K :=
      Nat.sub_add_cancel (Nat.le_of_lt hq)
    have hsq : 1 ≤ Fintype.card K ^ 2 := by nlinarith only [hq]
    have hsub' : Fintype.card K ^ 2 - 1 + 1 = Fintype.card K ^ 2 :=
      Nat.sub_add_cancel hsq
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_units, hcard] at hle
    have hmul := Nat.mul_le_mul_right (Fintype.card K - 1) hm
    nlinarith only [hq, hsub, hsub', hle, hmul]
  obtain ⟨a, ha⟩ := not_forall.mp hns
  refine ⟨a, ?_⟩
  intro h
  obtain ⟨i, t, ht⟩ := mem_peisertTypeConnectionSet.mp h
  apply ha
  refine ⟨(i, t), ?_⟩
  apply Units.ext
  exact ht.symm

private lemma clique_translate_injective
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ)
    {C : Finset L} (hC : (addCayley (peisertTypeConnectionSet K c)).IsClique (C : Set L))
    (a : Lˣ) (ha : (a : L) ∉ peisertTypeConnectionSet K c) :
    Function.Injective (fun z : C × K => (a : L) * algebraMap K L z.2 + (z.1 : L)) := by
  intro z w h
  dsimp only at h
  have hb : (z.1 : L) = (w.1 : L) := by
    by_contra hne
    have hd : (z.1 : L) - (w.1 : L) =
        (a : L) * algebraMap K L (w.2 - z.2) := by
      rw [map_sub, mul_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h)
    have ht : w.2 - z.2 ≠ 0 := by
      intro ht
      rw [ht, map_zero, mul_zero] at hd
      exact hne (sub_eq_zero.mp hd)
    have hh := (addCayley_peisertTypeConnectionSet_adj K c).mp (hC z.1.property w.1.property hne)
    rw [hd] at hh
    exact ha ((connection_mul_iff c (a : L) (Units.mk0 _ ht)).mp hh)
  have ht : z.2 = w.2 := by
    rw [hb] at h
    exact (algebraMap K L).injective
      (mul_left_cancel₀ a.ne_zero (add_right_cancel h))
  exact Prod.ext (Subtype.ext hb) ht

private lemma clique_card_le
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    {m : ℕ} (c : Fin m → Lˣ)
    (hcard : Fintype.card L = Fintype.card K ^ 2)
    {C : Finset L} (hC : (addCayley (peisertTypeConnectionSet K c)).IsClique (C : Set L))
    (a : Lˣ) (ha : (a : L) ∉ peisertTypeConnectionSet K c) :
    C.card ≤ Fintype.card K := by
  classical
  have hh := Fintype.card_le_of_injective _ (clique_translate_injective c hC a ha)
  simp only [Fintype.card_prod, Fintype.card_coe, hcard] at hh
  have hp : Fintype.card K > 0 := Fintype.card_pos
  nlinarith only [hh, hp]

private lemma maximum_card
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    {m : ℕ} (c : Fin m → Lˣ)
    (hcard : Fintype.card L = Fintype.card K ^ 2)
    (hbase : ∀ t : K, t ≠ 0 → algebraMap K L t ∈ peisertTypeConnectionSet K c)
    {C : Finset L} (hC : (addCayley (peisertTypeConnectionSet K c)).IsMaximumClique C)
    (a : Lˣ) (ha : (a : L) ∉ peisertTypeConnectionSet K c) :
    C.card = Fintype.card K := by
  classical
  apply Nat.le_antisymm (clique_card_le c hcard hC.isClique a ha)
  let B : Finset L := Finset.univ.image (algebraMap K L)
  have hB : (addCayley (peisertTypeConnectionSet K c)).IsClique (B : Set L) := by
    intro x hx y hy hxy
    apply (addCayley_peisertTypeConnectionSet_adj K c).mpr
    change x ∈ B at hx
    change y ∈ B at hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    rw [← map_sub]
    apply hbase
    intro huv
    exact hxy (congrArg (algebraMap K L) (sub_eq_zero.mp huv))
  have hsize : B.card = Fintype.card K := by
    exact Finset.card_image_of_injective _ (algebraMap K L).injective
  simpa only [hsize] using hC.maximum B hB

private lemma unique_sum {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P]
    (h : ∃! i, P i) : (∑ i : I, if P i then (1 : ℚ) else 0) = 1 := by
  obtain ⟨i, hi, hu⟩ := h
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    exact ite_eq_right (fun hj => hji (hu j hj))
  · simp

private theorem indicatorOne_eq_indicator {L : Type*} (s : Set L) :
    Set.indicatorOne (R := ℚ) s = s.indicator (fun _ => 1) := rfl

private lemma missing_line_sum
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    {m : ℕ} (c : Fin m → Lˣ)
    (hcard : Fintype.card L = Fintype.card K ^ 2)
    {C : Finset L} (hC : (addCayley (peisertTypeConnectionSet K c)).IsClique (C : Set L))
    (hsize : C.card = Fintype.card K)
    (a : Lˣ) (ha : (a : L) ∉ peisertTypeConnectionSet K c) (x : L) :
    (∑ y : C, Set.indicatorOne (R := ℚ) (line[K, (y : L), (a : L) + y] : Set L) x) = 1 := by
  classical
  let f : C × K → L := fun z => (a : L) * algebraMap K L z.2 + (z.1 : L)
  have hinj : Function.Injective f := clique_translate_injective c hC a ha
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [Fintype.card_prod, hsize, hcard, pow_two]⟩
  obtain ⟨⟨y, t⟩, ht⟩ := hbij.surjective x
  have hu : ∃! z : C, x ∈ (line[K, (z : L), (a : L) + (z : L)] : Set L) := by
    refine ⟨y, (mem_line_iff _ _ _).mpr ⟨t, ht.symm⟩, ?_⟩
    intro z hz
    obtain ⟨u, hu⟩ := (mem_line_iff _ _ _).mp hz
    have he : f (z, u) = f (y, t) := hu.symm.trans ht.symm
    exact congrArg Prod.fst (hinj he)
  simpa only [indicatorOne_eq_indicator, Set.indicator_apply] using
    unique_sum (fun y : C => x ∈ (line[K, (y : L), (a : L) + y] : Set L)) hu

private lemma line_center_sum
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    (a : Lˣ) (x : L) :
    (∑ b : L, Set.indicatorOne (R := ℚ) (line[K, b, (a : L) + b] : Set L) x) = Fintype.card K := by
  classical
  let f : K → L := fun t => x - (a : L) * algebraMap K L t
  have hinj : Function.Injective f := by
    intro s t h
    exact (algebraMap K L).injective
      (mul_left_cancel₀ a.ne_zero (sub_right_injective h))
  have hP : ∀ b, x ∈ (line[K, b, (a : L) + b] : Set L) ↔ ∃ t, f t = b := by
    intro b
    rw [mem_line_iff]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, sub_eq_iff_eq_add.mpr (by simpa [add_comm] using ht)⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [add_comm] using (sub_eq_iff_eq_add.mp ht)⟩
  simpa only [indicatorOne_eq_indicator, Set.indicator_apply] using
    sum_pred_card f hinj (fun b => x ∈ (line[K, b, (a : L) + b] : Set L)) hP

private lemma line_direction_count
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L] [DecidableEq L]
    (x y : L) (hne : x ≠ y) :
    (∑ a : Lˣ, Set.indicatorOne (R := ℚ) (line[K, y, (a : L) + y] : Set L) x) =
      Fintype.card K - 1 := by
  classical
  let d : Lˣ := Units.mk0 (x - y) (sub_ne_zero.mpr hne)
  let f : Kˣ → Lˣ := fun t => d * Units.map (algebraMap K L).toMonoidHom t
  have hinj : Function.Injective f := by
    intro s t h
    apply Units.ext
    apply (algebraMap K L).injective
    exact mul_left_cancel₀ d.ne_zero (congrArg Units.val h)
  have hP : ∀ a : Lˣ, x ∈ (line[K, y, (a : L) + y] : Set L) ↔ ∃ t, f t = a := by
    intro a
    rw [mem_line_iff]
    constructor
    · rintro ⟨u, hu⟩
      have hune : u ≠ 0 := by
        intro hz
        simp only [hz, map_zero, mul_zero, zero_add] at hu
        exact hne hu
      refine ⟨(Units.mk0 u hune)⁻¹, ?_⟩
      apply Units.ext
      change (x - y) * algebraMap K L u⁻¹ = (a : L)
      rw [show x - y = (a : L) * algebraMap K L u from
        (sub_eq_iff_eq_add.mpr hu)]
      rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hune, map_one, mul_one]
    · rintro ⟨t, ht⟩
      refine ⟨((t⁻¹ : Kˣ) : K), ?_⟩
      rw [← ht]
      change x = (x - y) * algebraMap K L (t : K) *
        algebraMap K L ((t⁻¹ : Kˣ) : K) + y
      simp only [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, sub_add_cancel]
  have hs := sum_pred_card f hinj
    (fun a : Lˣ => x ∈ (line[K, y, (a : L) + y] : Set L)) hP
  have hq : 1 ≤ Fintype.card K := Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  simpa only [indicatorOne_eq_indicator, Set.indicator_apply, Fintype.card_units, Nat.cast_sub hq,
    Nat.cast_one] using hs

private lemma line_direction_sum
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L] [DecidableEq L]
    (hcard : Fintype.card L = Fintype.card K ^ 2) (x y : L) :
    (∑ a : Lˣ, Set.indicatorOne (R := ℚ) (line[K, y, (a : L) + y] : Set L) x) =
      (Fintype.card K - 1 : ℚ) +
        ((Fintype.card K : ℚ) ^ 2 - Fintype.card K) *
          (if x = y then 1 else 0) := by
  classical
  by_cases h : x = y
  · subst y
    have hl : ∀ a : Lˣ, x ∈ (line[K, x, (a : L) + x] : Set L) :=
      fun a => (mem_line_iff _ _ _).mpr ⟨0, by simp⟩
    have hL : 1 ≤ Fintype.card L := Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    have hcount : (Fintype.card Lˣ : ℚ) = (Fintype.card K : ℚ) ^ 2 - 1 := by
      rw [Fintype.card_units, Nat.cast_sub hL, Nat.cast_one, hcard, Nat.cast_pow]
    simp only [indicatorOne_eq_indicator, Set.indicator_of_mem (hl _), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, hcount, ite_true]
    ring
  · simp only [ite_eq_right h, mul_zero, add_zero]
    exact line_direction_count x y h

private lemma centered_line_sum
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L] [DecidableEq L]
    (hcard : Fintype.card L = Fintype.card K ^ 2)
    (C : Finset L) (hsize : C.card = Fintype.card K) (x : L) :
    (∑ a : Lˣ,
        ((∑ y : C, Set.indicatorOne (R := ℚ) (line[K, (y : L), (a : L) + y] : Set L) x) - 1)) =
      (Fintype.card K : ℚ) * (Fintype.card K - 1) * Set.indicatorOne (R := ℚ) (C : Set L) x -
        (Fintype.card K - 1) := by
  classical
  have hind : (∑ y : C, if x = (y : L) then (1 : ℚ) else 0) =
      Set.indicatorOne (R := ℚ) (C : Set L) x := by
    rw [Finset.sum_coe_sort C (fun y : L => if x = y then (1 : ℚ) else 0)]
    simp [indicatorOne_eq_indicator, Set.indicator_apply, Finset.sum_ite_eq]
  have hL : 1 ≤ Fintype.card L := Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hcount : (Fintype.card Lˣ : ℚ) = (Fintype.card K : ℚ) ^ 2 - 1 := by
    rw [Fintype.card_units, Nat.cast_sub hL, Nat.cast_one, hcard, Nat.cast_pow]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [line_direction_sum hcard]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hind]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hsize,
    nsmul_eq_mul, mul_one, hcount]
  ring

private def canonicalSpan
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ) : Submodule ℚ (L → ℚ) :=
  Submodule.span ℚ {v | ∃ i : Fin m, ∃ b : L,
    v = Set.indicatorOne (R := ℚ) (line[K, b, (c i : L) + b] : Set L)}

private lemma line_mem_span
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (c : Fin m → Lˣ)
    (a : Lˣ) (ha : (a : L) ∈ peisertTypeConnectionSet K c) (b : L) :
    Set.indicatorOne (R := ℚ) (line[K, b, (a : L) + b] : Set L) ∈ canonicalSpan (K := K) c := by
  obtain ⟨i, t, ht⟩ := mem_peisertTypeConnectionSet.mp ha
  have hl : (line[K, b, (a : L) + b] : Set L) = (line[K, b, (c i : L) + b] : Set L) := by
    rw [ht]
    exact line_mul_scalar (c i : L) b t
  rw [hl]
  exact Submodule.subset_span ⟨i, b, rfl⟩

private lemma ones_mem_span
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Finite K] [Finite L] {m : ℕ} (c : Fin m → Lˣ)
    (hbase : ∀ t : K, t ≠ 0 → algebraMap K L t ∈ peisertTypeConnectionSet K c) :
    (fun _ : L => (1 : ℚ)) ∈ canonicalSpan (K := K) c := by
  classical
  have := Fintype.ofFinite K
  have := Fintype.ofFinite L
  have h1 : (1 : L) ∈ peisertTypeConnectionSet K c := by
    simpa only [map_one] using hbase 1 one_ne_zero
  have hs : (∑ b : L, Set.indicatorOne (R := ℚ) (line[K, b, (1 : L) + b] : Set L)) ∈
      canonicalSpan (K := K) c := by
    exact Submodule.sum_mem _ (fun b _ => line_mem_span c 1 h1 b)
  have heq : (∑ b : L, Set.indicatorOne (R := ℚ) (line[K, b, (1 : L) + b] : Set L)) =
      (Fintype.card K : ℚ) • (fun _ : L => (1 : ℚ)) := by
    funext x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, Units.val_one] using
      line_center_sum (K := K) (1 : Lˣ) x
  have hq : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hi := (canonicalSpan (K := K) c).smul_mem (Fintype.card K : ℚ)⁻¹ hs
  rw [heq, smul_smul, inv_mul_cancel₀ hq, one_smul] at hi
  exact hi

private lemma span_of_size
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    {m : ℕ} (c : Fin m → Lˣ)
    (hcard : Fintype.card L = Fintype.card K ^ 2)
    (hbase : ∀ t : K, t ≠ 0 → algebraMap K L t ∈ peisertTypeConnectionSet K c)
    {C : Finset L} (hC : (addCayley (peisertTypeConnectionSet K c)).IsClique (C : Set L))
    (hsize : C.card = Fintype.card K) :
    Set.indicatorOne (R := ℚ) (C : Set L) ∈ canonicalSpan (K := K) c := by
  classical
  let W := canonicalSpan (K := K) c
  let oneVector : L → ℚ := fun _ => 1
  have h1 : oneVector ∈ W := ones_mem_span c hbase
  have hs : (∑ a : Lˣ,
      ((∑ y : C, Set.indicatorOne (R := ℚ) (line[K, (y : L), (a : L) + y] : Set L)) -
        oneVector)) ∈ W := by
    apply W.sum_mem
    intro a _
    by_cases ha : (a : L) ∈ peisertTypeConnectionSet K c
    · exact W.sub_mem (W.sum_mem (fun y _ => line_mem_span c a ha y)) h1
    · have hz : (∑ y : C, Set.indicatorOne (R := ℚ) (line[K, (y : L), (a : L) + y] : Set L)) -
          oneVector = 0 := by
        funext x
        simp only [Pi.sub_apply, Finset.sum_apply, oneVector, Pi.zero_apply]
        rw [missing_line_sum c hcard hC hsize a ha, sub_self]
      rw [hz]
      exact W.zero_mem
  have hid : (∑ a : Lˣ,
      ((∑ y : C, Set.indicatorOne (R := ℚ) (line[K, (y : L), (a : L) + y] : Set L)) - oneVector)) =
      ((Fintype.card K : ℚ) * (Fintype.card K - 1)) • Set.indicatorOne (R := ℚ) (C : Set L) -
        (Fintype.card K - 1 : ℚ) • oneVector := by
    funext x
    simpa only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      oneVector, mul_one] using centered_line_sum hcard C hsize x
  rw [hid] at hs
  have hscaled := W.add_mem hs (W.smul_mem (Fintype.card K - 1 : ℚ) h1)
  rw [sub_add_cancel] at hscaled
  have hq : (Fintype.card K : ℚ) > 1 := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hfactor : (Fintype.card K : ℚ) * (Fintype.card K - 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt (lt_trans zero_lt_one hq)) (ne_of_gt (sub_pos.mpr hq))
  have hh := W.smul_mem ((Fintype.card K : ℚ) * (Fintype.card K - 1))⁻¹ hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hfactor, one_smul] using hh

/-- For a finite field of order `q` and an extension of order `q²`,
the characteristic vector of a maximum clique lies in the rational span of the characteristic
vectors of the affine lines in the selected directions. There are at most `q` representatives,
and the connection set contains every nonzero element of the embedded base field.
The paper states this result for odd `q`. The same proof works in every characteristic. -/
theorem IsMaximumClique.indicatorOne_mem_span_peisertType
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    (hcard : Fintype.card L = Fintype.card K ^ 2)
    {m : ℕ} {c : Fin m → Lˣ} (hm : m ≤ Fintype.card K)
    (hbase : ∀ t : K, t ≠ 0 → algebraMap K L t ∈ peisertTypeConnectionSet K c)
    {C : Finset L} (hC : (addCayley (peisertTypeConnectionSet K c)).IsMaximumClique C) :
    Set.indicatorOne (R := ℚ) (C : Set L) ∈ Submodule.span ℚ
      {v | ∃ (i : Fin m) (b : L),
        v = Set.indicatorOne (R := ℚ) (line[K, b, (c i : L) + b] : Set L)} := by
  obtain ⟨a, ha⟩ := missing_direction c hm hcard
  have hsize := maximum_card c hcard hbase hC a ha
  exact span_of_size c hcard hbase hC.isClique hsize

end SimpleGraph
