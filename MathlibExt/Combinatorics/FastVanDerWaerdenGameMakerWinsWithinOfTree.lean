/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Disjoint
import Mathlib.Order.Disjoint
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree criterion for fast wins

Let $S$ be a finite set of natural numbers and $p$ a
natural number. Let $T$ be a finite rooted tree with root $r$ whose vertices are pairwise
distinct rationals, such that every path from $r$ down to a vertex has at most $p$ vertices and
some such path has exactly $p$ vertices (so $T$ has height $p - 1$). Suppose that for every leaf
$v$ the set of vertices on the path from $r$ to $v$ contains a copy $aS + b$ of $S$ with
rationals $a > 0$ and $b$, and that every vertex other than the root that is not a leaf has at
least two children. Then, starting from the position where no number has been claimed, Maker
wins the $S$-game within $p$ moves.

Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
"Fast Winning Strategies in a Generalized van der Waerden Game",
*INTEGERS* 26 (2026), Article A40 (arXiv:2309.11367), Proposition 1.
-/

set_option autoImplicit false

namespace MetaMathlibExt.FastVanDerWaerdenGame

open Finset

private theorem makerWinsWithin_of_containsCopy (S : Finset ℕ) (k : ℕ) (M B : Finset ℕ)
    (h : ContainsCopy S M) : MakerWinsWithin S k M B := by
  induction k generalizing M B with
  | zero => exact h
  | succ k _ => exact Or.inl h

private theorem isInt_mul_of_den_dvd (q : ℚ) (D : ℕ) (h : q.den ∣ D) :
    ∃ k : ℤ, (D : ℚ) * q = (k : ℚ) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  have hq := Rat.den_mul_eq_num q
  push_cast
  nlinarith only [hq]

private theorem exists_nat_of_isInt_nonneg (q : ℚ) (k : ℤ) (hk : q = (k : ℚ))
    (h0 : 0 ≤ q) : ∃ n : ℕ, (n : ℚ) = q := by
  have hk0 : 0 ≤ k := by exact_mod_cast hk ▸ h0
  have h1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  refine ⟨k.toNat, ?_⟩
  calc ((k.toNat : ℕ) : ℚ) = (((k.toNat : ℤ)) : ℚ) := (Int.cast_natCast _).symm
    _ = (k : ℚ) := by rw [h1]
    _ = q := hk.symm

private theorem one_le_abs_of_isInt_ne_zero (q : ℚ) (k : ℤ) (hk : q = (k : ℚ))
    (h0 : q ≠ 0) : 1 ≤ |q| := by
  have hk0 : k ≠ 0 := by
    intro he
    exact h0 (hk.trans (by simp [he]))
  have h1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
  have he : |q| = ((k.natAbs : ℕ) : ℚ) := by
    rw [hk, ← Int.cast_abs, ← Nat.cast_natAbs]
  rw [he]
  exact_mod_cast h1

open scoped Classical in
private theorem makerWinsWithin_of_tree_of_allDegree (S : Finset ℕ) (p : ℕ) (r : ℚ)
    (N : Finset (List ℚ)) (hroot : [r] ∈ N) (hstart : ∀ l ∈ N, [r] <+: l)
    (hdistinct : ∀ l₁ ∈ N, ∀ l₂ ∈ N, l₁.getLast? = l₂.getLast? → l₁ = l₂)
    (hheight : (∀ l ∈ N, l.length ≤ p) ∧ ∃ l ∈ N, l.length = p)
    (hcopy : ∀ l ∈ N, (∀ x, l ++ [x] ∉ N) →
      ∃ C ⊆ l.toFinset, IsRatCopy (S.image fun s : ℕ => (s : ℚ)) C)
    (hdegAll : ∀ l ∈ N, (∃ x, l ++ [x] ∈ N) →
      2 ≤ (N.filter fun l' => l <+: l' ∧ l'.length = l.length + 1).card) :
    MakerWinsWithin S p ∅ ∅ := by
  have hne : ∀ l ∈ N, l ≠ [] := by
    intro l hl he
    obtain ⟨t, ht⟩ := hstart l hl
    simp [he] at ht
  have hp1 : 1 ≤ p := by
    have h1 := hheight.1 [r] hroot
    simpa using h1
  set V : Finset ℚ := N.biUnion (fun l => l.toFinset) with hV
  have hmemV : ∀ (l : List ℚ), l ∈ N → ∀ v ∈ l.toFinset, v ∈ V := by
    intro l hl v hv
    simp only [hV, mem_biUnion, List.mem_toFinset] at hv ⊢
    exact ⟨l, hl, hv⟩
  have hex : ∀ l : List ℚ, ∃ C : Finset ℚ, ∃ a b : ℚ, 0 < a ∧ C ⊆ l.toFinset ∧
      (l ∈ N → (∀ x, l ++ [x] ∉ N) →
        C = (S.image fun s : ℕ => (s : ℚ)).image fun x => a * x + b) := by
    intro l
    by_cases hleaf : l ∈ N ∧ ∀ x, l ++ [x] ∉ N
    · obtain ⟨hlN, hleaf⟩ := hleaf
      obtain ⟨C, hCsub, a, b, ha, hCeq⟩ := hcopy l hlN hleaf
      exact ⟨C, a, b, ha, hCsub, fun _ _ => hCeq⟩
    · exact ⟨∅, 1, 0, one_pos, empty_subset _,
        fun hlN hleaf' => (hleaf ⟨hlN, hleaf'⟩).elim⟩
  choose C a b ha hCsub hCeq using hex
  set A0 : ℕ := V.prod (fun v => v.den) with hA0
  set B0 : ℕ := N.prod (fun l => (a l).den * (b l).den) with hB0
  set D : ℕ := A0 * B0 with hD
  have hDpos : 0 < D := by
    apply Nat.mul_pos
    · rw [hA0]
      exact Finset.prod_pos fun v _ => v.den_pos
    · rw [hB0]
      exact Finset.prod_pos fun l _ => Nat.mul_pos (a l).den_pos (b l).den_pos
  have hDv : ∀ v ∈ V, v.den ∣ D := by
    intro v hv
    have h1 : v.den ∣ A0 := by
      rw [hA0]
      exact Finset.dvd_prod_of_mem _ hv
    have h2 : A0 ∣ D := by
      rw [hD]
      exact dvd_mul_right _ _
    exact dvd_trans h1 h2
  have hDa : ∀ l ∈ N, (a l).den ∣ D := by
    intro l hl
    have h1 : (a l).den ∣ (a l).den * (b l).den := dvd_mul_right _ _
    have h2 : (a l).den * (b l).den ∣ B0 := by
      rw [hB0]
      exact Finset.dvd_prod_of_mem _ hl
    have h3 : B0 ∣ D := by
      rw [hD]
      exact dvd_mul_left _ _
    exact dvd_trans (dvd_trans h1 h2) h3
  have hDb : ∀ l ∈ N, (b l).den ∣ D := by
    intro l hl
    have h1 : (b l).den ∣ (a l).den * (b l).den := dvd_mul_left _ _
    have h2 : (a l).den * (b l).den ∣ B0 := by
      rw [hB0]
      exact Finset.dvd_prod_of_mem _ hl
    have h3 : B0 ∣ D := by
      rw [hD]
      exact dvd_mul_left _ _
    exact dvd_trans (dvd_trans h1 h2) h3
  set S0 : ℚ := V.sum (fun v => |(D : ℚ) * v|) with hS0
  have hS0ge : ∀ v ∈ V, |(D : ℚ) * v| ≤ S0 := by
    intro v hv
    rw [hS0]
    apply Finset.single_le_sum _ hv
    intro w _
    exact abs_nonneg _
  obtain ⟨T, hT⟩ := exists_nat_ge S0
  have hTge : ∀ v ∈ V, 0 ≤ (D : ℚ) * v + (T : ℚ) := by
    intro v hv
    have h1 : -S0 ≤ (D : ℚ) * v := by
      have h2 : -|(D : ℚ) * v| ≤ (D : ℚ) * v := neg_abs_le _
      have h3 : -S0 ≤ -|(D : ℚ) * v| := by
        apply neg_le_neg
        exact hS0ge v hv
      exact le_trans h3 h2
    have h4 : (-(T : ℚ)) ≤ (D : ℚ) * v := by
      have h5 : (-(T : ℚ)) ≤ -S0 := by
        apply neg_le_neg
        exact_mod_cast hT
      exact le_trans h5 h1
    linarith only [h4]
  have hIntV : ∀ v ∈ V, ∃ k : ℤ, (D : ℚ) * v + (T : ℚ) = (k : ℚ) := by
    intro v hv
    obtain ⟨k, hk⟩ := isInt_mul_of_den_dvd v D (hDv v hv)
    refine ⟨k + T, ?_⟩
    push_cast
    linarith only [hk]
  have hfex : ∀ v : ℚ, ∃ n : ℕ, (v ∈ V → (n : ℚ) = (D : ℚ) * v + (T : ℚ)) ∧
      (v ∉ V → n = 0) := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨k, hk⟩ := hIntV v hv
      obtain ⟨n, hn⟩ := exists_nat_of_isInt_nonneg _ k hk (hTge v hv)
      exact ⟨n, fun _ => hn, fun h => (h hv).elim⟩
    · exact ⟨0, fun h => (hv h).elim, fun _ => rfl⟩
  choose f hf using hfex
  have hfV : ∀ v ∈ V, ((f v : ℕ) : ℚ) = (D : ℚ) * v + (T : ℚ) := by
    intro v hv
    exact (hf v).1 hv
  have hfinj : ∀ v1 ∈ V, ∀ v2 ∈ V, f v1 = f v2 → v1 = v2 := by
    intro v1 hv1 v2 hv2 he
    have e1 := hfV v1 hv1
    have e2 := hfV v2 hv2
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hDpos
    have heQ : (D : ℚ) * v1 + (T : ℚ) = (D : ℚ) * v2 + (T : ℚ) := by
      rw [← e1, ← e2, he]
    have hmul : (D : ℚ) * v1 = (D : ℚ) * v2 := add_right_cancel heQ
    exact mul_left_cancel₀ hD0 hmul
  have hLeafCopy : ∀ l ∈ N, (∀ x, l ++ [x] ∉ N) → ∀ M' : Finset ℕ,
      (∀ v ∈ l.toFinset, f v ∈ M') → ContainsCopy S M' := by
    intro l hlN hleaf M' hM'
    have hCeq' := hCeq l hlN hleaf
    obtain ⟨ka, hka⟩ := isInt_mul_of_den_dvd (a l) D (hDa l hlN)
    obtain ⟨kb, hkb⟩ := isInt_mul_of_den_dvd (b l) D (hDb l hlN)
    have hDposQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
    have hApos : (0 : ℚ) < (D : ℚ) * (a l) := mul_pos hDposQ (ha l)
    have hkapos : 0 < ka := by
      have h1 : (0 : ℚ) < (ka : ℚ) := by rw [← hka]; exact hApos
      exact_mod_cast h1
    set A : ℕ := ka.toNat with hA
    have hAposN : 0 < A := by
      rw [hA]
      exact Int.pos_iff_toNat_pos.mp hkapos
    have hAeq : ((A : ℕ) : ℚ) = (D : ℚ) * (a l) := by
      have h1 : ((A : ℕ) : ℤ) = ka := Int.toNat_of_nonneg (le_of_lt hkapos)
      have h2 : ((A : ℕ) : ℚ) = ((ka : ℤ) : ℚ) := by
        calc ((A : ℕ) : ℚ) = ((((A : ℕ) : ℤ)) : ℚ) := (Int.cast_natCast _).symm
          _ = ((ka : ℤ) : ℚ) := by rw [h1]
      rw [h2, ← hka]
    set B : ℤ := kb + (T : ℤ) with hB
    have hBeq : ((B : ℤ) : ℚ) = (D : ℚ) * (b l) + (T : ℚ) := by
      rw [hB]
      push_cast
      linarith only [hkb]
    refine ⟨A, hAposN, B, ?_⟩
    intro s hs
    have hsq : (s : ℚ) ∈ S.image (fun s : ℕ => (s : ℚ)) := mem_image.mpr ⟨s, hs, rfl⟩
    have hqC : (a l) * (s : ℚ) + (b l) ∈ C l := by
      rw [hCeq']
      exact mem_image.mpr ⟨(s : ℚ), hsq, rfl⟩
    have hqL : (a l) * (s : ℚ) + (b l) ∈ l.toFinset := hCsub l hqC
    have hqV : (a l) * (s : ℚ) + (b l) ∈ V := hmemV l hlN _ hqL
    refine ⟨f ((a l) * (s : ℚ) + (b l)), hM' _ hqL, ?_⟩
    have hfQ := hfV _ hqV
    have hcalc : ((f ((a l) * (s : ℚ) + (b l)) : ℕ) : ℚ) =
        ((A : ℕ) : ℚ) * (s : ℚ) + ((B : ℤ) : ℚ) := by
      rw [hfQ, hAeq, hBeq]
      ring
    have hcalcZ : ((((f ((a l) * (s : ℚ) + (b l)) : ℕ) : ℤ)) : ℚ) =
        (((((A * s : ℕ) : ℤ) + B : ℤ)) : ℚ) := by
      have h1 : ((((f ((a l) * (s : ℚ) + (b l)) : ℕ) : ℤ)) : ℚ) =
          ((f ((a l) * (s : ℚ) + (b l)) : ℕ) : ℚ) := Int.cast_natCast _
      have h2 : (((((A * s : ℕ) : ℤ) + B : ℤ)) : ℚ) =
          ((A : ℕ) : ℚ) * (s : ℚ) + ((B : ℤ) : ℚ) := by push_cast; ring
      rw [h1, h2]
      exact hcalc
    have hfinal : (((f ((a l) * (s : ℚ) + (b l)) : ℕ) : ℤ)) =
        (((A * s : ℕ) : ℤ) + B : ℤ) := Int.cast_injective hcalcZ
    simpa using hfinal
  set E : List ℚ → Finset ℚ :=
    fun l => (N.filter (fun l' => l <+: l')).image (fun l' => l'.getLastD 0) with hE
  set Ef : List ℚ → Finset ℕ := fun l => (E l).image f with hEf
  have hlast_mem : ∀ l : List ℚ, l ≠ [] → l.getLastD 0 ∈ l.toFinset := by
    intro l hl
    obtain ⟨a, t, rfl⟩ : ∃ a t, l = a :: t := List.exists_cons_of_ne_nil hl
    have h1 : (a :: t).getLastD 0 = t.getLastD a := List.getLastD_cons
    have h2 : t.getLastD a ∈ a :: t := List.getLastD_mem_cons
    rw [h1]
    simpa using h2
  have hEself : ∀ l ∈ N, l.getLastD 0 ∈ E l := by
    intro l hl
    simp only [hE]
    apply mem_image.mpr
    refine ⟨l, ?_, rfl⟩
    simp only [mem_filter]
    exact ⟨hl, List.prefix_rfl⟩
  have hEsub : ∀ l c : List ℚ, l <+: c → E c ⊆ E l := by
    intro l c hlc v hv
    simp only [hE, mem_image, mem_filter] at hv ⊢
    obtain ⟨l', ⟨hl'N, hcl'⟩, rfl⟩ := hv
    exact ⟨l', ⟨hl'N, hlc.trans hcl'⟩, rfl⟩
  have hEV : ∀ l : List ℚ, ∀ v ∈ E l, v ∈ V := by
    intro l v hv
    simp only [hE, mem_image, mem_filter] at hv
    obtain ⟨l', ⟨hl'N, _⟩, rfl⟩ := hv
    exact hmemV l' hl'N _ (hlast_mem l' (hne l' hl'N))
  have hgetLast_eq : ∀ l₁ l₂ : List ℚ, l₁ ≠ [] → l₂ ≠ [] →
      l₁.getLastD 0 = l₂.getLastD 0 → l₁.getLast? = l₂.getLast? := by
    intro l₁ l₂ h1 h2 he
    have e1 : l₁.getLast? = some (l₁.getLastD 0) := by
      have h1' := List.getLast?_eq_some_getLast h1
      have h2' : l₁.getLast h1 = l₁.getLastD 0 := by
        have hg := List.getLastD_eq_getLast? (l := l₁) (a := 0)
        rw [h1'] at hg
        simpa using hg.symm
      rw [h1', h2']
    have e2 : l₂.getLast? = some (l₂.getLastD 0) := by
      have h1' := List.getLast?_eq_some_getLast h2
      have h2' : l₂.getLast h2 = l₂.getLastD 0 := by
        have hg := List.getLastD_eq_getLast? (l := l₂) (a := 0)
        rw [h1'] at hg
        simpa using hg.symm
      rw [h1', h2']
    rw [e1, e2, he]
  have hdrop : ∀ l : List ℚ, l ≠ [] → l.dropLast ++ [l.getLastD 0] = l := by
    intro l hl
    have h1 := List.dropLast_append_getLast hl
    have h2 : l.getLast hl = l.getLastD 0 := by
      have hg := List.getLastD_eq_getLast? (l := l) (a := 0)
      have h1' := List.getLast?_eq_some_getLast hl
      rw [h1'] at hg
      simpa using hg.symm
    rw [h2] at h1
    exact h1
  have H : ∀ (k : ℕ) (l : List ℚ) (M B : Finset ℕ), l ∈ N → k = p - l.length + 1 →
      (∀ v ∈ l.dropLast.toFinset, f v ∈ M) →
      Disjoint M (Ef l) → Disjoint B (Ef l) → MakerWinsWithin S k M B := by
    intro k
    induction k with
    | zero =>
      intro l M B hlN hk _ _ _
      have hlen := hheight.1 l hlN
      omega
    | succ k' ih =>
      intro l M B hlN hk hM hDM hDB
      have hlen : l.length ≤ p := hheight.1 l hlN
      have hk' : k' = p - l.length := by omega
      have hlnil : l ≠ [] := hne l hlN
      set x : ℕ := f (l.getLastD 0) with hx
      have hlastV : l.getLastD 0 ∈ V := hmemV l hlN _ (hlast_mem l hlnil)
      have hxEf : x ∈ Ef l := by
        simp only [hx, hEf]
        apply mem_image.mpr
        exact ⟨l.getLastD 0, hEself l hlN, rfl⟩
      have hxM : x ∉ M := Finset.disjoint_left.mp (disjoint_comm.mp hDM) hxEf
      have hxB : x ∉ B := Finset.disjoint_left.mp (disjoint_comm.mp hDB) hxEf
      refine Or.inr ⟨x, hxM, hxB, ?_⟩
      intro y hyx hyM hyB
      by_cases hleaf : ∀ x, l ++ [x] ∉ N
      · have hM' : ∀ v ∈ l.toFinset, f v ∈ insert x M := by
          intro v hv
          have hmem : v ∈ l := List.mem_toFinset.mp hv
          have hdecomp := hdrop l hlnil
          rw [← hdecomp] at hmem
          have hmem2 := List.mem_append.mp hmem
          cases hmem2 with
          | inl hdropMem =>
            have hvDrop : v ∈ l.dropLast.toFinset := List.mem_toFinset.mpr hdropMem
            have hfvM := hM v hvDrop
            exact mem_insert_of_mem hfvM
          | inr hlastMem =>
            have hveq : v = l.getLastD 0 := by
              simpa using hlastMem
            rw [hveq]
            simp only [hx, mem_insert_self]
        have hCC := hLeafCopy l hlN hleaf (insert x M) hM'
        exact makerWinsWithin_of_containsCopy S k' _ _ hCC
      · have hex : ∃ x, l ++ [x] ∈ N := by
          by_contra h
          exact hleaf (fun x hx => h ⟨x, hx⟩)
        have hcard := hdegAll l hlN hex
        have h1lt : 1 < (N.filter fun l' => l <+: l' ∧ l'.length = l.length + 1).card := by
          omega
        obtain ⟨c1, hc1, c2, hc2, hne12⟩ := Finset.one_lt_card.mp h1lt
        simp only [mem_filter] at hc1 hc2
        obtain ⟨hc1N, hlc1, hlen1⟩ := hc1
        obtain ⟨hc2N, hlc2, hlen2⟩ := hc2
        have hdisjE : Disjoint (E c1) (E c2) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [hE, mem_image, mem_filter] at hv1 hv2
          obtain ⟨l1', ⟨hl1N, hcl1'⟩, heq1⟩ := hv1
          obtain ⟨l2', ⟨hl2N, hcl2'⟩, heq2⟩ := hv2
          have hlast_eq : l1'.getLastD 0 = l2'.getLastD 0 := heq1.trans heq2.symm
          have hgetEq := hgetLast_eq l1' l2' (hne l1' hl1N) (hne l2' hl2N) hlast_eq
          have heq : l1' = l2' := hdistinct l1' hl1N l2' hl2N hgetEq
          subst heq
          have e1 := List.prefix_iff_eq_take.mp hcl1'
          have e2 := List.prefix_iff_eq_take.mp hcl2'
          have hlenEq : c1.length = c2.length := by rw [hlen1, hlen2]
          have heq2 : c1 = c2 := e1.trans (by rw [hlenEq]; exact e2.symm)
          exact hne12 heq2
        have hdisjEf : Disjoint (Ef c1) (Ef c2) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          simp only [hEf, mem_image] at hn1 hn2
          obtain ⟨v1, hv1, heq1⟩ := hn1
          obtain ⟨v2, hv2, heq2⟩ := hn2
          have hfeq : f v1 = f v2 := heq1.trans heq2.symm
          have hv1V := hEV c1 v1 hv1
          have hv2V := hEV c2 v2 hv2
          have hveq : v1 = v2 := hfinj v1 hv1V v2 hv2V hfeq
          subst hveq
          exact Finset.disjoint_left.mp hdisjE hv1 hv2
        have hchoice : y ∉ Ef c1 ∨ y ∉ Ef c2 := by
          by_contra h
          push Not at h
          obtain ⟨h1, h2⟩ := h
          have hmem := Finset.disjoint_left.mp hdisjEf h1 h2
          exact hmem
        have hdropChild : ∀ c : List ℚ, l <+: c → c.length = l.length + 1 →
            c.dropLast = l := by
          intro c hlc hlen
          obtain ⟨t, ht⟩ := hlc
          have hlenT : t.length = 1 := by
            have h1 : c.length = (l ++ t).length := by rw [← ht]
            rw [List.length_append] at h1
            omega
          have htne : t ≠ [] := by
            intro he
            simp [he] at hlenT
          obtain ⟨w, t', rfl⟩ := List.exists_cons_of_ne_nil htne
          have ht'nil : t' = [] := by
            have h1 : (w :: t').length = 1 := hlenT
            simpa using h1
          subst ht'nil
          have hcEq : c = l ++ [w] := ht.symm
          rw [hcEq, List.dropLast_concat]
        have hxEfC : ∀ c : List ℚ, c ∈ N → l <+: c → c.length = l.length + 1 →
            x ∉ Ef c := by
          intro c hcN hlc hlen hvx
          simp only [hEf, mem_image] at hvx
          obtain ⟨v, hvE, heq⟩ := hvx
          have hvV := hEV c v hvE
          have hlastEq : v = l.getLastD 0 := by
            have hfeq : f v = f (l.getLastD 0) := heq.trans hx
            exact hfinj v hvV _ hlastV hfeq
          subst hlastEq
          simp only [hE, mem_image, mem_filter] at hvE
          obtain ⟨l', ⟨hl'N, hcl'⟩, heqL⟩ := hvE
          have hlast_eq : l'.getLastD 0 = l.getLastD 0 := heqL
          have hgetEq := hgetLast_eq l' l (hne l' hl'N) hlnil hlast_eq
          have heqLL : l' = l := hdistinct l' hl'N l hlN hgetEq
          have hlenLE : c.length ≤ l'.length := by
            have h1 := List.prefix_iff_eq_take.mp hcl'
            rw [h1, List.length_take]
            exact Nat.min_le_right _ _
          rw [heqLL, hlen] at hlenLE
          omega
        have hM'l : ∀ v ∈ l.toFinset, f v ∈ insert x M := by
          intro v hv
          have hmem : v ∈ l := List.mem_toFinset.mp hv
          have hdecomp := hdrop l hlnil
          rw [← hdecomp] at hmem
          have hmem2 := List.mem_append.mp hmem
          cases hmem2 with
          | inl hdropMem =>
            have hvDrop : v ∈ l.dropLast.toFinset := List.mem_toFinset.mpr hdropMem
            have hfvM := hM v hvDrop
            exact mem_insert_of_mem hfvM
          | inr hlastMem =>
            have hveq : v = l.getLastD 0 := by
              simpa using hlastMem
            rw [hveq]
            simp only [hx, mem_insert_self]
        cases hchoice with
        | inl hy1 =>
          have hlenC1 : c1.length ≤ p := hheight.1 c1 hc1N
          have hk'c1 : k' = p - c1.length + 1 := by omega
          have hdrop1 := hdropChild c1 hlc1 hlen1
          have hMc1 : ∀ v ∈ c1.dropLast.toFinset, f v ∈ insert x M := by
            rw [hdrop1]
            exact hM'l
          have hEfSub1 : Ef c1 ⊆ Ef l := by
            simp only [hEf]
            apply Finset.image_subset_image
            exact hEsub l c1 hlc1
          have hDMc1 : Disjoint M (Ef c1) := Disjoint.mono_right hEfSub1 hDM
          have hx1 : x ∉ Ef c1 := hxEfC c1 hc1N hlc1 hlen1
          have hDM'1 : Disjoint (insert x M) (Ef c1) :=
            Finset.disjoint_insert_left.mpr ⟨hx1, hDMc1⟩
          have hDBc1 : Disjoint B (Ef c1) := Disjoint.mono_right hEfSub1 hDB
          have hDB'1 : Disjoint (insert y B) (Ef c1) :=
            Finset.disjoint_insert_left.mpr ⟨hy1, hDBc1⟩
          exact ih c1 (insert x M) (insert y B) hc1N hk'c1 hMc1 hDM'1 hDB'1
        | inr hy2 =>
          have hlenC2 : c2.length ≤ p := hheight.1 c2 hc2N
          have hk'c2 : k' = p - c2.length + 1 := by omega
          have hdrop2 := hdropChild c2 hlc2 hlen2
          have hMc2 : ∀ v ∈ c2.dropLast.toFinset, f v ∈ insert x M := by
            rw [hdrop2]
            exact hM'l
          have hEfSub2 : Ef c2 ⊆ Ef l := by
            simp only [hEf]
            apply Finset.image_subset_image
            exact hEsub l c2 hlc2
          have hDMc2 : Disjoint M (Ef c2) := Disjoint.mono_right hEfSub2 hDM
          have hx2 : x ∉ Ef c2 := hxEfC c2 hc2N hlc2 hlen2
          have hDM'2 : Disjoint (insert x M) (Ef c2) :=
            Finset.disjoint_insert_left.mpr ⟨hx2, hDMc2⟩
          have hDBc2 : Disjoint B (Ef c2) := Disjoint.mono_right hEfSub2 hDB
          have hDB'2 : Disjoint (insert y B) (Ef c2) :=
            Finset.disjoint_insert_left.mpr ⟨hy2, hDBc2⟩
          exact ih c2 (insert x M) (insert y B) hc2N hk'c2 hMc2 hDM'2 hDB'2
  have hk0 : p = p - [r].length + 1 := by
    simp
    omega
  have hM0 : ∀ v ∈ [r].dropLast.toFinset, f v ∈ (∅ : Finset ℕ) := by
    intro v hv
    have hnil : [r].dropLast = [] := rfl
    rw [hnil] at hv
    simp at hv
  have hD0 : Disjoint (∅ : Finset ℕ) (Ef [r]) := Finset.disjoint_empty_left _
  exact H p [r] ∅ ∅ hroot hk0 hM0 hD0 hD0

open scoped Classical in
/-- **Tree criterion for fast wins.** Let $S$ be a finite set of natural numbers and $p$ a
natural number. Let $T$ be a finite rooted tree with root $r$ whose vertices are pairwise
distinct rationals, such that every path from $r$ down to a vertex has at most $p$ vertices and
some such path has exactly $p$ vertices (so $T$ has height $p - 1$). Suppose that for every leaf
$v$ the set of vertices on the path from $r$ to $v$ contains a copy $aS + b$ of $S$ with
rationals $a > 0$ and $b$, and that every vertex other than the root that is not a leaf has at
least two children. Then, starting from the position where no number has been claimed, Maker
wins the $S$-game within $p$ moves.

The tree is given by the finite set of its root-to-vertex paths, each recorded as the list of
rationals along it.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Proposition 1
(`integers-2026-A40-prop-1`). -/
public theorem makerWinsWithin_of_tree (S : Finset ℕ) (p : ℕ) (r : ℚ)
    (N : Finset (List ℚ)) (hroot : [r] ∈ N) (hstart : ∀ l ∈ N, [r] <+: l)
    (hprefix : ∀ l ∈ N, ∀ l', l' <+: l → l' ≠ [] → l' ∈ N)
    (hdistinct : ∀ l₁ ∈ N, ∀ l₂ ∈ N, l₁.getLast? = l₂.getLast? → l₁ = l₂)
    (hheight : (∀ l ∈ N, l.length ≤ p) ∧ ∃ l ∈ N, l.length = p)
    (hcopy : ∀ l ∈ N, (∀ x, l ++ [x] ∉ N) →
      ∃ C ⊆ l.toFinset, IsRatCopy (S.image fun s : ℕ => (s : ℚ)) C)
    (hdeg : ∀ l ∈ N, l ≠ [r] → (∃ x, l ++ [x] ∈ N) →
      2 ≤ (N.filter fun l' => l <+: l' ∧ l'.length = l.length + 1).card) :
    MakerWinsWithin S p ∅ ∅ := by
  by_cases hexRoot : ∃ x, [r] ++ [x] ∈ N
  · obtain ⟨x0, hx0⟩ := hexRoot
    have hne : ∀ l ∈ N, l ≠ [] := by
      intro l hl he
      obtain ⟨t, ht⟩ := hstart l hl
      simp [he] at ht
    have hx0ne : x0 ≠ r := by
      intro he
      rw [he] at hx0
      have h1 : ([r] ++ [r]).getLast? = [r].getLast? := by simp
      have heq := hdistinct _ hx0 _ hroot h1
      have hlenEq := congrArg List.length heq
      have hlen1 : ([r] ++ [r]).length = 2 := by simp
      have hlen2 : ([r] : List ℚ).length = 1 := by simp
      omega
    set V0 : Finset ℚ := N.biUnion (fun l => l.toFinset) with hV0
    have hmemV0 : ∀ l ∈ N, ∀ v ∈ l.toFinset, v ∈ V0 := by
      intro l hl v hv
      simp only [hV0, mem_biUnion, List.mem_toFinset] at hv ⊢
      exact ⟨l, hl, hv⟩
    have hrV0 : r ∈ V0 := hmemV0 [r] hroot r (by simp)
    have hx0V0 : x0 ∈ V0 := by
      have hmem : x0 ∈ ([r] ++ [x0]).toFinset := by simp
      exact hmemV0 _ hx0 _ hmem
    set D0 : ℕ := V0.prod (fun v => v.den) with hD0
    have hD0pos : 0 < D0 := by
      rw [hD0]
      exact Finset.prod_pos fun v _ => v.den_pos
    have hD0dv : ∀ v ∈ V0, v.den ∣ D0 := by
      intro v hv
      rw [hD0]
      exact Finset.dvd_prod_of_mem _ hv
    have hIntD0 : ∀ v ∈ V0, ∃ k : ℤ, (D0 : ℚ) * (v - r) = (k : ℚ) := by
      intro v hv
      obtain ⟨kv, hkv⟩ := isInt_mul_of_den_dvd v D0 (hD0dv v hv)
      obtain ⟨kr, hkr⟩ := isInt_mul_of_den_dvd r D0 (hD0dv r hrV0)
      refine ⟨kv - kr, ?_⟩
      push_cast
      linarith only [hkv, hkr]
    set M0 : ℚ := V0.sum (fun v => |(D0 : ℚ) * (v - r)|) with hM0
    have hM0ge : ∀ v ∈ V0, |(D0 : ℚ) * (v - r)| ≤ M0 := by
      intro v hv
      rw [hM0]
      apply Finset.single_le_sum _ hv
      intro w _
      exact abs_nonneg _
    obtain ⟨kx0, hkx0⟩ := hIntD0 x0 hx0V0
    have hx0ne0 : (D0 : ℚ) * (x0 - r) ≠ 0 := by
      have h1 : x0 - r ≠ 0 := sub_ne_zero.mpr hx0ne
      have hD0ne : (D0 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hD0pos
      exact mul_ne_zero hD0ne h1
    have hM0ge1 : (1 : ℚ) ≤ M0 := by
      have h1 : (1 : ℚ) ≤ |(D0 : ℚ) * (x0 - r)| :=
        one_le_abs_of_isInt_ne_zero _ kx0 hkx0 hx0ne0
      exact le_trans h1 (hM0ge x0 hx0V0)
    obtain ⟨K, hK⟩ := exists_nat_gt M0
    have hK2 : 2 ≤ K := by
      have h1 : (1 : ℚ) < (K : ℚ) := lt_of_le_of_lt hM0ge1 hK
      have h2 : 1 < K := by exact_mod_cast h1
      omega
    have hKposQ : (0 : ℚ) < (K : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hK2
    have hdisjV : ∀ v ∈ V0, ∀ w ∈ V0, (K : ℚ) * (v - r) = w - r → v = r := by
      intro v hv w hw heq
      by_contra hne
      have hD0ne : (D0 : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hD0pos
      have hvrne : v - r ≠ 0 := sub_ne_zero.mpr hne
      have hDvrne : (D0 : ℚ) * (v - r) ≠ 0 := mul_ne_zero hD0ne hvrne
      obtain ⟨kvr, hkvr⟩ := hIntD0 v hv
      have hge1 : (1 : ℚ) ≤ |(D0 : ℚ) * (v - r)| :=
        one_le_abs_of_isInt_ne_zero _ kvr hkvr hDvrne
      have hDmul : (D0 : ℚ) * ((K : ℚ) * (v - r)) = (D0 : ℚ) * (w - r) := by
        rw [heq]
      have hKmul : (K : ℚ) * ((D0 : ℚ) * (v - r)) = (D0 : ℚ) * (w - r) := by
        linarith only [hDmul]
      have habs : (K : ℚ) * |(D0 : ℚ) * (v - r)| = |(D0 : ℚ) * (w - r)| := by
        have h1 : |(K : ℚ) * ((D0 : ℚ) * (v - r))| = |(D0 : ℚ) * (w - r)| := by
          rw [hKmul]
        rw [abs_mul, abs_of_nonneg (le_of_lt hKposQ)] at h1
        exact h1
      have hleM : |(D0 : ℚ) * (w - r)| ≤ M0 := hM0ge w hw
      have hgeK : (K : ℚ) ≤ (K : ℚ) * |(D0 : ℚ) * (v - r)| := by
        have h1 : (K : ℚ) * 1 ≤ (K : ℚ) * |(D0 : ℚ) * (v - r)| := by
          apply mul_le_mul_of_nonneg_left hge1 (le_of_lt hKposQ)
        simpa using h1
      have hlt : (K : ℚ) * |(D0 : ℚ) * (v - r)| < (K : ℚ) := by
        rw [habs]
        exact lt_of_le_of_lt hleM hK
      linarith only [hgeK, hlt]
    set f1 : ℚ → ℚ := fun v => v - r with hf1
    set f2 : ℚ → ℚ := fun v => (K : ℚ) * (v - r) with hf2
    have hf1inj : Function.Injective f1 := by
      intro a b h
      simpa [hf1] using h
    have hf2inj : Function.Injective f2 := by
      intro a b h
      simp only [hf2] at h
      have hKne : (K : ℚ) ≠ 0 := ne_of_gt hKposQ
      have hsub : a - r = b - r := mul_left_cancel₀ hKne h
      linarith only [hsub]
    have hf1r : f1 r = 0 := by simp [hf1]
    have hf2r : f2 r = 0 := by simp [hf2]
    set N1 : Finset (List ℚ) := N.image (fun l => l.map f1) with hN1
    set N2 : Finset (List ℚ) := N.image (fun l => l.map f2) with hN2
    set N' : Finset (List ℚ) := N1 ∪ N2 with hN'
    have hroot' : [(0 : ℚ)] ∈ N' := by
      simp only [hN', mem_union, hN1, hN2, mem_image]
      left
      refine ⟨[r], hroot, ?_⟩
      simp [hf1r]
    have hstart' : ∀ l' ∈ N', [(0 : ℚ)] <+: l' := by
      intro l' hl'
      simp only [hN', mem_union, hN1, hN2, mem_image] at hl'
      cases hl' with
      | inl h1 =>
        obtain ⟨l, hlN, rfl⟩ := h1
        have hpre := hstart l hlN
        have hmap := hpre.map f1
        have hsingleton : ([r].map f1) = [(0 : ℚ)] := by simp [hf1r]
        rw [hsingleton] at hmap
        exact hmap
      | inr h2 =>
        obtain ⟨l, hlN, rfl⟩ := h2
        have hpre := hstart l hlN
        have hmap := hpre.map f2
        have hsingleton : ([r].map f2) = [(0 : ℚ)] := by simp [hf2r]
        rw [hsingleton] at hmap
        exact hmap
    have hheight' : (∀ l' ∈ N', l'.length ≤ p) ∧ ∃ l' ∈ N', l'.length = p := by
      constructor
      · intro l' hl'
        simp only [hN', mem_union, hN1, hN2, mem_image] at hl'
        cases hl' with
        | inl h1 =>
          obtain ⟨l, hlN, rfl⟩ := h1
          simp only [List.length_map]
          exact hheight.1 l hlN
        | inr h2 =>
          obtain ⟨l, hlN, rfl⟩ := h2
          simp only [List.length_map]
          exact hheight.1 l hlN
      · obtain ⟨l, hlN, hlen⟩ := hheight.2
        refine ⟨l.map f1, ?_, ?_⟩
        · simp only [hN', mem_union, hN1, mem_image]
          left
          exact ⟨l, hlN, rfl⟩
        · simp only [List.length_map]
          exact hlen
    have hdistinct' : ∀ l₁' ∈ N', ∀ l₂' ∈ N', l₁'.getLast? = l₂'.getLast? → l₁' = l₂' := by
      intro l₁' hl₁' l₂' hl₂' heq
      simp only [hN', mem_union, hN1, hN2, mem_image] at hl₁' hl₂'
      cases hl₁' with
      | inl h1 =>
        cases hl₂' with
        | inl h2 =>
          obtain ⟨l₁, hl₁N, rfl⟩ := h1
          obtain ⟨l₂, hl₂N, rfl⟩ := h2
          simp only [List.getLast?_map] at heq
          have hinj := Option.map_injective hf1inj
          have heq2 := hinj heq
          have heq3 := hdistinct l₁ hl₁N l₂ hl₂N heq2
          rw [heq3]
        | inr h2 =>
          obtain ⟨l₁, hl₁N, rfl⟩ := h1
          obtain ⟨l₂, hl₂N, rfl⟩ := h2
          have hn1 := hne l₁ hl₁N
          have hn2 := hne l₂ hl₂N
          simp only [List.getLast?_map] at heq
          have e1 := List.getLast?_eq_some_getLast hn1
          have e2 := List.getLast?_eq_some_getLast hn2
          rw [e1, e2] at heq
          simp only [Option.map_some] at heq
          have hfeq : f1 (l₁.getLast hn1) = f2 (l₂.getLast hn2) := Option.some_inj.mp heq
          have hv1V : l₁.getLast hn1 ∈ V0 :=
            hmemV0 l₁ hl₁N _ (List.mem_toFinset.mpr (List.getLast_mem hn1))
          have hv2V : l₂.getLast hn2 ∈ V0 :=
            hmemV0 l₂ hl₂N _ (List.mem_toFinset.mpr (List.getLast_mem hn2))
          have heqV : (K : ℚ) * (l₂.getLast hn2 - r) = l₁.getLast hn1 - r := by
            have h1 : f1 (l₁.getLast hn1) = l₁.getLast hn1 - r := rfl
            have h2 : f2 (l₂.getLast hn2) = (K : ℚ) * (l₂.getLast hn2 - r) := rfl
            rw [h1, h2] at hfeq
            exact hfeq.symm
          have hv2r : l₂.getLast hn2 = r := hdisjV _ hv2V _ hv1V heqV
          have hv1r : l₁.getLast hn1 = r := by
            have h0 : f1 (l₁.getLast hn1) = 0 := by
              rw [hfeq, hv2r]
              simp [hf2r]
            have h1 : l₁.getLast hn1 - r = 0 := by simpa [hf1] using h0
            linarith only [h1]
          have hl1eq : l₁ = [r] := by
            have h1 : l₁.getLast? = [r].getLast? := by
              rw [e1, hv1r]
              simp
            exact hdistinct l₁ hl₁N [r] hroot h1
          have hl2eq : l₂ = [r] := by
            have h1 : l₂.getLast? = [r].getLast? := by
              rw [e2, hv2r]
              simp
            exact hdistinct l₂ hl₂N [r] hroot h1
          rw [hl1eq, hl2eq]
          simp [hf1r, hf2r]
      | inr h1 =>
        cases hl₂' with
        | inl h2 =>
          obtain ⟨l₁, hl₁N, rfl⟩ := h1
          obtain ⟨l₂, hl₂N, rfl⟩ := h2
          have hn1 := hne l₁ hl₁N
          have hn2 := hne l₂ hl₂N
          simp only [List.getLast?_map] at heq
          have e1 := List.getLast?_eq_some_getLast hn1
          have e2 := List.getLast?_eq_some_getLast hn2
          rw [e1, e2] at heq
          simp only [Option.map_some] at heq
          have hfeq : f2 (l₁.getLast hn1) = f1 (l₂.getLast hn2) := Option.some_inj.mp heq
          have hv1V : l₁.getLast hn1 ∈ V0 :=
            hmemV0 l₁ hl₁N _ (List.mem_toFinset.mpr (List.getLast_mem hn1))
          have hv2V : l₂.getLast hn2 ∈ V0 :=
            hmemV0 l₂ hl₂N _ (List.mem_toFinset.mpr (List.getLast_mem hn2))
          have heqV : (K : ℚ) * (l₁.getLast hn1 - r) = l₂.getLast hn2 - r := by
            have h1 : f2 (l₁.getLast hn1) = (K : ℚ) * (l₁.getLast hn1 - r) := rfl
            have h2 : f1 (l₂.getLast hn2) = l₂.getLast hn2 - r := rfl
            rw [h1, h2] at hfeq
            exact hfeq
          have hv1r : l₁.getLast hn1 = r := hdisjV _ hv1V _ hv2V heqV
          have hv2r : l₂.getLast hn2 = r := by
            have h0 : f1 (l₂.getLast hn2) = 0 := by
              rw [← hfeq, hv1r]
              simp [hf2r]
            have h1 : l₂.getLast hn2 - r = 0 := by simpa [hf1] using h0
            linarith only [h1]
          have hl1eq : l₁ = [r] := by
            have h1 : l₁.getLast? = [r].getLast? := by
              rw [e1, hv1r]
              simp
            exact hdistinct l₁ hl₁N [r] hroot h1
          have hl2eq : l₂ = [r] := by
            have h1 : l₂.getLast? = [r].getLast? := by
              rw [e2, hv2r]
              simp
            exact hdistinct l₂ hl₂N [r] hroot h1
          rw [hl1eq, hl2eq]
          simp [hf1r, hf2r]
        | inr h2 =>
          obtain ⟨l₁, hl₁N, rfl⟩ := h1
          obtain ⟨l₂, hl₂N, rfl⟩ := h2
          simp only [List.getLast?_map] at heq
          have hinj := Option.map_injective hf2inj
          have heq2 := hinj heq
          have heq3 := hdistinct l₁ hl₁N l₂ hl₂N heq2
          rw [heq3]
    have hcopy' : ∀ l' ∈ N', (∀ x, l' ++ [x] ∉ N') →
        ∃ C ⊆ l'.toFinset, IsRatCopy (S.image fun s : ℕ => (s : ℚ)) C := by
      intro l' hl' hleaf'
      simp only [hN', mem_union, hN1, hN2, mem_image] at hl'
      cases hl' with
      | inl h1 =>
        obtain ⟨l, hlN, rfl⟩ := h1
        have hleaf : ∀ x, l ++ [x] ∉ N := by
          intro x hx
          have hmem : (l.map f1 ++ [f1 x]) ∈ N' := by
            simp only [hN', mem_union, hN1, mem_image]
            left
            refine ⟨l ++ [x], hx, ?_⟩
            simp
          exact hleaf' (f1 x) hmem
        obtain ⟨C, hCsub, a, b, ha, hCeq⟩ := hcopy l hlN hleaf
        refine ⟨C.image f1, ?_, a, b - r, ha, ?_⟩
        · intro v hv
          simp only [mem_image] at hv
          obtain ⟨c, hcC, rfl⟩ := hv
          have hcL := hCsub hcC
          have hcmem : c ∈ l := List.mem_toFinset.mp hcL
          have hmapmem : f1 c ∈ l.map f1 := List.mem_map.mpr ⟨c, hcmem, rfl⟩
          exact List.mem_toFinset.mpr hmapmem
        · rw [hCeq, image_image]
          congr 1
          funext x
          simp only [Function.comp_apply, hf1]
          ring
      | inr h2 =>
        obtain ⟨l, hlN, rfl⟩ := h2
        have hleaf : ∀ x, l ++ [x] ∉ N := by
          intro x hx
          have hmem : (l.map f2 ++ [f2 x]) ∈ N' := by
            simp only [hN', mem_union, hN2, mem_image]
            right
            refine ⟨l ++ [x], hx, ?_⟩
            simp
          exact hleaf' (f2 x) hmem
        obtain ⟨C, hCsub, a, b, ha, hCeq⟩ := hcopy l hlN hleaf
        refine ⟨C.image f2, ?_, (K : ℚ) * a, (K : ℚ) * (b - r), mul_pos hKposQ ha, ?_⟩
        · intro v hv
          simp only [mem_image] at hv
          obtain ⟨c, hcC, rfl⟩ := hv
          have hcL := hCsub hcC
          have hcmem : c ∈ l := List.mem_toFinset.mp hcL
          have hmapmem : f2 c ∈ l.map f2 := List.mem_map.mpr ⟨c, hcmem, rfl⟩
          exact List.mem_toFinset.mpr hmapmem
        · rw [hCeq, image_image]
          congr 1
          funext x
          simp only [Function.comp_apply, hf2]
          ring
    have hdegAll' : ∀ l' ∈ N', (∃ x, l' ++ [x] ∈ N') →
        2 ≤ (N'.filter fun l'' => l' <+: l'' ∧ l''.length = l'.length + 1).card := by
      intro l' hl' hex'
      by_cases heq0 : l' = [(0 : ℚ)]
      · subst heq0
        have hKne1 : (K : ℚ) ≠ 1 := by
          have h2 : (2 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK2
          linarith only [h2]
        have hx0sub : x0 - r ≠ 0 := sub_ne_zero.mpr hx0ne
        have hne12 : f1 x0 ≠ f2 x0 := by
          simp only [hf1, hf2]
          intro he
          have h1 : (K : ℚ) * (x0 - r) = 1 * (x0 - r) := by linarith only [he]
          have h2 : (K : ℚ) = 1 := mul_right_cancel₀ hx0sub h1
          exact hKne1 h2
        have hc1mem : ([(0 : ℚ), f1 x0]) ∈ N'.filter
            (fun l'' => [(0 : ℚ)] <+: l'' ∧ l''.length = [(0 : ℚ)].length + 1) := by
          simp only [mem_filter]
          constructor
          · simp only [hN', mem_union, hN1, mem_image]
            left
            refine ⟨[r, x0], ?_, ?_⟩
            · have heq : [r] ++ [x0] = [r, x0] := rfl
              rw [← heq]
              exact hx0
            · simp [hf1r]
          · constructor
            · exact ⟨[f1 x0], rfl⟩
            · simp
        have hc2mem : ([(0 : ℚ), f2 x0]) ∈ N'.filter
            (fun l'' => [(0 : ℚ)] <+: l'' ∧ l''.length = [(0 : ℚ)].length + 1) := by
          simp only [mem_filter]
          constructor
          · simp only [hN', mem_union, hN2, mem_image]
            right
            refine ⟨[r, x0], ?_, ?_⟩
            · have heq : [r] ++ [x0] = [r, x0] := rfl
              rw [← heq]
              exact hx0
            · simp [hf2r]
          · constructor
            · exact ⟨[f2 x0], rfl⟩
            · simp
        have hneC : [(0 : ℚ), f1 x0] ≠ [(0 : ℚ), f2 x0] := by
          intro he
          have h1 : f1 x0 = f2 x0 := by
            have h2 := congrArg List.tail he
            simpa using h2
          exact hne12 h1
        have h1lt : 1 < (N'.filter
            (fun l'' => [(0 : ℚ)] <+: l'' ∧ l''.length = [(0 : ℚ)].length + 1)).card :=
          Finset.one_lt_card.mpr ⟨_, hc1mem, _, hc2mem, hneC⟩
        omega
      · simp only [hN', mem_union, hN1, hN2, mem_image] at hl'
        cases hl' with
        | inl h1 =>
          obtain ⟨l, hlN, rfl⟩ := h1
          have hlne : l ≠ [r] := by
            intro he
            subst he
            simp [hf1r] at heq0
          obtain ⟨x', hx'⟩ := hex'
          simp only [hN', mem_union, hN1, hN2, mem_image] at hx'
          cases hx' with
          | inl hx1 =>
            obtain ⟨l0, hl0N, heqM⟩ := hx1
            have hpre' : l.map f1 <+: l.map f1 ++ [x'] := ⟨[x'], rfl⟩
            have hpreM : l.map f1 <+: l0.map f1 := heqM.symm ▸ hpre'
            have hpreO : l <+: l0 := (List.prefix_map_iff_of_injective hf1inj).mp hpreM
            have hlenM : (l.map f1 ++ [x']).length = (l0.map f1).length := by
              rw [← heqM]
            have hlen0 : l0.length = l.length + 1 := by
              have h1 : (l.map f1 ++ [x']).length = l.length + 1 := by
                simp [List.length_map]
              have h2 : (l0.map f1).length = l0.length := by simp
              omega
            obtain ⟨t, ht⟩ := hpreO
            have hlenT : t.length = 1 := by
              have h1 : l0.length = (l ++ t).length := by rw [← ht]
              rw [List.length_append] at h1
              omega
            have htne : t ≠ [] := by
              intro he
              simp [he] at hlenT
            obtain ⟨w, t', rfl⟩ := List.exists_cons_of_ne_nil htne
            have ht'nil : t' = [] := by
              have h1 : (w :: t').length = 1 := hlenT
              simpa using h1
            subst ht'nil
            have hexO : ∃ x, l ++ [x] ∈ N := ⟨w, ht.symm ▸ hl0N⟩
            have hcardO := hdeg l hlN hlne hexO
            have h1ltO : 1 < (N.filter
                fun l' => l <+: l' ∧ l'.length = l.length + 1).card := by omega
            obtain ⟨c1, hc1, c2, hc2, hne12⟩ := Finset.one_lt_card.mp h1ltO
            simp only [mem_filter] at hc1 hc2
            obtain ⟨hc1N, hlc1, hlen1⟩ := hc1
            obtain ⟨hc2N, hlc2, hlen2⟩ := hc2
            have hmapInj := hf1inj.list_map
            have hneM : c1.map f1 ≠ c2.map f1 := fun he => hne12 (hmapInj he)
            have hc1mem : c1.map f1 ∈ N'.filter
                (fun l'' => l.map f1 <+: l'' ∧ l''.length = (l.map f1).length + 1) := by
              simp only [mem_filter]
              constructor
              · simp only [hN', mem_union, hN1, mem_image]
                left
                exact ⟨c1, hc1N, rfl⟩
              · constructor
                · exact hlc1.map f1
                · simp [List.length_map, hlen1]
            have hc2mem : c2.map f1 ∈ N'.filter
                (fun l'' => l.map f1 <+: l'' ∧ l''.length = (l.map f1).length + 1) := by
              simp only [mem_filter]
              constructor
              · simp only [hN', mem_union, hN1, mem_image]
                left
                exact ⟨c2, hc2N, rfl⟩
              · constructor
                · exact hlc2.map f1
                · simp [List.length_map, hlen2]
            have h1lt : 1 < (N'.filter
                (fun l'' => l.map f1 <+: l'' ∧ l''.length = (l.map f1).length + 1)).card :=
              Finset.one_lt_card.mpr ⟨_, hc1mem, _, hc2mem, hneM⟩
            omega
          | inr hx2 =>
            obtain ⟨l0, hl0N, heqM⟩ := hx2
            have hl'N' : l.map f1 ∈ N' := by
              simp only [hN', mem_union, hN1, mem_image]
              left
              exact ⟨l, hlN, rfl⟩
            have hpre0 := hstart' _ hl'N'
            have hlen_ge2 : 2 ≤ (l.map f1).length := by
              obtain ⟨t, ht⟩ := hpre0
              have htne : t ≠ [] := by
                intro he
                subst he
                simp at ht
                exact heq0 ht.symm
              have hlenT : 1 ≤ t.length := by
                have h1 : t.length ≠ 0 := by
                  intro he
                  exact htne (List.length_eq_zero_iff.mp he)
                omega
              have hlenE : (l.map f1).length = 1 + t.length := by
                have h1 : l.map f1 = [(0 : ℚ)] ++ t := ht.symm
                calc (l.map f1).length = ([(0 : ℚ)] ++ t).length := by rw [h1]
                  _ = 1 + t.length := by simp; omega
              omega
            have hlenL : 2 ≤ l.length := by
              have h1 : (l.map f1).length = l.length := by simp
              omega
            obtain ⟨tl, htl⟩ := hstart l hlN
            have hlenTl : 1 ≤ tl.length := by
              have h1 : l.length = 1 + tl.length := by
                have h2 : l = [(r : ℚ)] ++ tl := htl.symm
                calc l.length = ([(r : ℚ)] ++ tl).length := by rw [h2]
                  _ = 1 + tl.length := by simp; omega
              omega
            have htlne : tl ≠ [] := by
              intro he
              have h1 : tl.length = 0 := by simp [he]
              omega
            obtain ⟨v1, tl', rfl⟩ := List.exists_cons_of_ne_nil htlne
            have hl_eq : l = [r, v1] ++ tl' := by
              have h1 : l = [(r : ℚ)] ++ (v1 :: tl') := htl.symm
              simpa [List.append_assoc] using h1
            have hrv1N : [r, v1] ∈ N := by
              apply hprefix l hlN [r, v1] _ (by simp)
              exact ⟨tl', hl_eq.symm⟩
            have hv1ne : v1 ≠ r := by
              intro he
              rw [he] at hrv1N
              have h1 : ([r, r].getLast?) = [r].getLast? := by simp
              have heq := hdistinct _ hrv1N _ hroot h1
              have hlenEq := congrArg List.length heq
              simp at hlenEq
            have hv1V : v1 ∈ V0 := by
              have hmem : v1 ∈ ([r, v1].toFinset) := by simp
              exact hmemV0 _ hrv1N _ hmem
            have hlen0 : 3 ≤ l0.length := by
              have h1 : (l0.map f2).length = l0.length := by simp
              have h2 : (l.map f1 ++ [x']).length = (l.map f1).length + 1 := by
                simp
              have heqL : (l0.map f2).length = (l.map f1 ++ [x']).length := by
                rw [heqM]
              omega
            obtain ⟨t0, ht0⟩ := hstart l0 hl0N
            have hlenT0 : 2 ≤ t0.length := by
              have h1 : l0.length = 1 + t0.length := by
                have h2 : l0 = [(r : ℚ)] ++ t0 := ht0.symm
                calc l0.length = ([(r : ℚ)] ++ t0).length := by rw [h2]
                  _ = 1 + t0.length := by simp; omega
              omega
            have ht0ne : t0 ≠ [] := by
              intro he
              have h1 : t0.length = 0 := by simp [he]
              omega
            obtain ⟨w1, t0', rfl⟩ := List.exists_cons_of_ne_nil ht0ne
            have hl0_eq : l0 = [r, w1] ++ t0' := by
              have h1 : l0 = [(r : ℚ)] ++ (w1 :: t0') := ht0.symm
              simpa [List.append_assoc] using h1
            have hrw1N : [r, w1] ∈ N := by
              apply hprefix l0 hl0N [r, w1] _ (by simp)
              exact ⟨t0', hl0_eq.symm⟩
            have hw1ne : w1 ≠ r := by
              intro he
              rw [he] at hrw1N
              have h1 : ([r, r].getLast?) = [r].getLast? := by simp
              have heq := hdistinct _ hrw1N _ hroot h1
              have hlenEq := congrArg List.length heq
              simp at hlenEq
            have hw1V : w1 ∈ V0 := by
              have hmem : w1 ∈ ([r, w1].toFinset) := by simp
              exact hmemV0 _ hrw1N _ hmem
            have hmap1 : l.map f1 = [(0 : ℚ), f1 v1] ++ (tl'.map f1) := by
              have h1 : l = [r, v1] ++ tl' := hl_eq
              calc l.map f1 = ([r, v1] ++ tl').map f1 := by rw [h1]
                _ = [(0 : ℚ), f1 v1] ++ (tl'.map f1) := by simp [hf1r]
            have hmap0 : l0.map f2 = [(0 : ℚ), f2 w1] ++ (t0'.map f2) := by
              have h1 : l0 = [r, w1] ++ t0' := hl0_eq
              calc l0.map f2 = ([r, w1] ++ t0').map f2 := by rw [h1]
                _ = [(0 : ℚ), f2 w1] ++ (t0'.map f2) := by simp [hf2r]
            have hpre' : l.map f1 <+: l.map f1 ++ [x'] := ⟨[x'], rfl⟩
            have hpreM : l.map f1 <+: l0.map f2 := heqM.symm ▸ hpre'
            have hp1 : [(0 : ℚ), f1 v1] <+: l0.map f2 := by
              have h1 : [(0 : ℚ), f1 v1] <+: l.map f1 := ⟨tl'.map f1, hmap1.symm⟩
              exact h1.trans hpreM
            have hp2 : [(0 : ℚ), f2 w1] <+: l0.map f2 := ⟨t0'.map f2, hmap0.symm⟩
            have e1 := List.prefix_iff_eq_take.mp hp1
            have e2 := List.prefix_iff_eq_take.mp hp2
            have hlenEq : [(0 : ℚ), f1 v1].length = [(0 : ℚ), f2 w1].length := by
              simp
            have heq2 : [(0 : ℚ), f1 v1] = [(0 : ℚ), f2 w1] :=
              e1.trans (by rw [hlenEq]; exact e2.symm)
            have hfeq : f1 v1 = f2 w1 := by
              have h2 := congrArg List.tail heq2
              simpa using h2
            have heqV : (K : ℚ) * (w1 - r) = v1 - r := by
              have h1 : f1 v1 = v1 - r := rfl
              have h2 : f2 w1 = (K : ℚ) * (w1 - r) := rfl
              rw [h1, h2] at hfeq
              exact hfeq.symm
            have hw1r : w1 = r := hdisjV _ hw1V _ hv1V heqV
            exact (hw1ne hw1r).elim
        | inr h2 =>
          obtain ⟨l, hlN, rfl⟩ := h2
          have hlne : l ≠ [r] := by
            intro he
            subst he
            simp [hf2r] at heq0
          obtain ⟨x', hx'⟩ := hex'
          simp only [hN', mem_union, hN1, hN2, mem_image] at hx'
          cases hx' with
          | inl hx1 =>
            obtain ⟨l0, hl0N, heqM⟩ := hx1
            have hl'N' : l.map f2 ∈ N' := by
              simp only [hN', mem_union, hN2, mem_image]
              right
              exact ⟨l, hlN, rfl⟩
            have hpre0 := hstart' _ hl'N'
            have hlen_ge2 : 2 ≤ (l.map f2).length := by
              obtain ⟨t, ht⟩ := hpre0
              have htne : t ≠ [] := by
                intro he
                subst he
                simp at ht
                exact heq0 ht.symm
              have hlenT : 1 ≤ t.length := by
                have h1 : t.length ≠ 0 := by
                  intro he
                  exact htne (List.length_eq_zero_iff.mp he)
                omega
              have hlenE : (l.map f2).length = 1 + t.length := by
                have h1 : l.map f2 = [(0 : ℚ)] ++ t := ht.symm
                calc (l.map f2).length = ([(0 : ℚ)] ++ t).length := by rw [h1]
                  _ = 1 + t.length := by simp; omega
              omega
            have hlenL : 2 ≤ l.length := by
              have h1 : (l.map f2).length = l.length := by simp
              omega
            obtain ⟨tl, htl⟩ := hstart l hlN
            have hlenTl : 1 ≤ tl.length := by
              have h1 : l.length = 1 + tl.length := by
                have h2 : l = [(r : ℚ)] ++ tl := htl.symm
                calc l.length = ([(r : ℚ)] ++ tl).length := by rw [h2]
                  _ = 1 + tl.length := by simp; omega
              omega
            have htlne : tl ≠ [] := by
              intro he
              have h1 : tl.length = 0 := by simp [he]
              omega
            obtain ⟨v1, tl', rfl⟩ := List.exists_cons_of_ne_nil htlne
            have hl_eq : l = [r, v1] ++ tl' := by
              have h1 : l = [(r : ℚ)] ++ (v1 :: tl') := htl.symm
              simpa [List.append_assoc] using h1
            have hrv1N : [r, v1] ∈ N := by
              apply hprefix l hlN [r, v1] _ (by simp)
              exact ⟨tl', hl_eq.symm⟩
            have hv1ne : v1 ≠ r := by
              intro he
              rw [he] at hrv1N
              have h1 : ([r, r].getLast?) = [r].getLast? := by simp
              have heq := hdistinct _ hrv1N _ hroot h1
              have hlenEq := congrArg List.length heq
              simp at hlenEq
            have hv1V : v1 ∈ V0 := by
              have hmem : v1 ∈ ([r, v1].toFinset) := by simp
              exact hmemV0 _ hrv1N _ hmem
            have hlen0 : 3 ≤ l0.length := by
              have h1 : (l0.map f1).length = l0.length := by simp
              have h2 : (l.map f2 ++ [x']).length = (l.map f2).length + 1 := by
                simp
              have heqL : (l0.map f1).length = (l.map f2 ++ [x']).length := by
                rw [heqM]
              omega
            obtain ⟨t0, ht0⟩ := hstart l0 hl0N
            have hlenT0 : 2 ≤ t0.length := by
              have h1 : l0.length = 1 + t0.length := by
                have h2 : l0 = [(r : ℚ)] ++ t0 := ht0.symm
                calc l0.length = ([(r : ℚ)] ++ t0).length := by rw [h2]
                  _ = 1 + t0.length := by simp; omega
              omega
            have ht0ne : t0 ≠ [] := by
              intro he
              have h1 : t0.length = 0 := by simp [he]
              omega
            obtain ⟨w1, t0', rfl⟩ := List.exists_cons_of_ne_nil ht0ne
            have hl0_eq : l0 = [r, w1] ++ t0' := by
              have h1 : l0 = [(r : ℚ)] ++ (w1 :: t0') := ht0.symm
              simpa [List.append_assoc] using h1
            have hrw1N : [r, w1] ∈ N := by
              apply hprefix l0 hl0N [r, w1] _ (by simp)
              exact ⟨t0', hl0_eq.symm⟩
            have hw1ne : w1 ≠ r := by
              intro he
              rw [he] at hrw1N
              have h1 : ([r, r].getLast?) = [r].getLast? := by simp
              have heq := hdistinct _ hrw1N _ hroot h1
              have hlenEq := congrArg List.length heq
              simp at hlenEq
            have hw1V : w1 ∈ V0 := by
              have hmem : w1 ∈ ([r, w1].toFinset) := by simp
              exact hmemV0 _ hrw1N _ hmem
            have hmap1 : l.map f2 = [(0 : ℚ), f2 v1] ++ (tl'.map f2) := by
              have h1 : l = [r, v1] ++ tl' := hl_eq
              calc l.map f2 = ([r, v1] ++ tl').map f2 := by rw [h1]
                _ = [(0 : ℚ), f2 v1] ++ (tl'.map f2) := by simp [hf2r]
            have hmap0 : l0.map f1 = [(0 : ℚ), f1 w1] ++ (t0'.map f1) := by
              have h1 : l0 = [r, w1] ++ t0' := hl0_eq
              calc l0.map f1 = ([r, w1] ++ t0').map f1 := by rw [h1]
                _ = [(0 : ℚ), f1 w1] ++ (t0'.map f1) := by simp [hf1r]
            have hpre' : l.map f2 <+: l.map f2 ++ [x'] := ⟨[x'], rfl⟩
            have hpreM : l.map f2 <+: l0.map f1 := heqM.symm ▸ hpre'
            have hp1 : [(0 : ℚ), f2 v1] <+: l0.map f1 := by
              have h1 : [(0 : ℚ), f2 v1] <+: l.map f2 := ⟨tl'.map f2, hmap1.symm⟩
              exact h1.trans hpreM
            have hp2 : [(0 : ℚ), f1 w1] <+: l0.map f1 := ⟨t0'.map f1, hmap0.symm⟩
            have e1 := List.prefix_iff_eq_take.mp hp1
            have e2 := List.prefix_iff_eq_take.mp hp2
            have hlenEq : [(0 : ℚ), f2 v1].length = [(0 : ℚ), f1 w1].length := by
              simp
            have heq2 : [(0 : ℚ), f2 v1] = [(0 : ℚ), f1 w1] :=
              e1.trans (by rw [hlenEq]; exact e2.symm)
            have hfeq : f2 v1 = f1 w1 := by
              have h2 := congrArg List.tail heq2
              simpa using h2
            have heqV : (K : ℚ) * (v1 - r) = w1 - r := by
              have h1 : f2 v1 = (K : ℚ) * (v1 - r) := rfl
              have h2 : f1 w1 = w1 - r := rfl
              rw [h1, h2] at hfeq
              exact hfeq
            have hv1r : v1 = r := hdisjV _ hv1V _ hw1V heqV
            exact (hv1ne hv1r).elim
          | inr hx2 =>
            obtain ⟨l0, hl0N, heqM⟩ := hx2
            have hpre' : l.map f2 <+: l.map f2 ++ [x'] := ⟨[x'], rfl⟩
            have hpreM : l.map f2 <+: l0.map f2 := heqM.symm ▸ hpre'
            have hpreO : l <+: l0 := (List.prefix_map_iff_of_injective hf2inj).mp hpreM
            have hlenM : (l.map f2 ++ [x']).length = (l0.map f2).length := by
              rw [← heqM]
            have hlen0 : l0.length = l.length + 1 := by
              have h1 : (l.map f2 ++ [x']).length = l.length + 1 := by
                simp [List.length_map]
              have h2 : (l0.map f2).length = l0.length := by simp
              omega
            obtain ⟨t, ht⟩ := hpreO
            have hlenT : t.length = 1 := by
              have h1 : l0.length = (l ++ t).length := by rw [← ht]
              rw [List.length_append] at h1
              omega
            have htne : t ≠ [] := by
              intro he
              simp [he] at hlenT
            obtain ⟨w, t', rfl⟩ := List.exists_cons_of_ne_nil htne
            have ht'nil : t' = [] := by
              have h1 : (w :: t').length = 1 := hlenT
              simpa using h1
            subst ht'nil
            have hexO : ∃ x, l ++ [x] ∈ N := ⟨w, ht.symm ▸ hl0N⟩
            have hcardO := hdeg l hlN hlne hexO
            have h1ltO : 1 < (N.filter
                fun l' => l <+: l' ∧ l'.length = l.length + 1).card := by omega
            obtain ⟨c1, hc1, c2, hc2, hne12⟩ := Finset.one_lt_card.mp h1ltO
            simp only [mem_filter] at hc1 hc2
            obtain ⟨hc1N, hlc1, hlen1⟩ := hc1
            obtain ⟨hc2N, hlc2, hlen2⟩ := hc2
            have hmapInj := hf2inj.list_map
            have hneM : c1.map f2 ≠ c2.map f2 := fun he => hne12 (hmapInj he)
            have hc1mem : c1.map f2 ∈ N'.filter
                (fun l'' => l.map f2 <+: l'' ∧ l''.length = (l.map f2).length + 1) := by
              simp only [mem_filter]
              constructor
              · simp only [hN', mem_union, hN2, mem_image]
                right
                exact ⟨c1, hc1N, rfl⟩
              · constructor
                · exact hlc1.map f2
                · simp [List.length_map, hlen1]
            have hc2mem : c2.map f2 ∈ N'.filter
                (fun l'' => l.map f2 <+: l'' ∧ l''.length = (l.map f2).length + 1) := by
              simp only [mem_filter]
              constructor
              · simp only [hN', mem_union, hN2, mem_image]
                right
                exact ⟨c2, hc2N, rfl⟩
              · constructor
                · exact hlc2.map f2
                · simp [List.length_map, hlen2]
            have h1lt : 1 < (N'.filter
                (fun l'' => l.map f2 <+: l'' ∧ l''.length = (l.map f2).length + 1)).card :=
              Finset.one_lt_card.mpr ⟨_, hc1mem, _, hc2mem, hneM⟩
            omega
    exact makerWinsWithin_of_tree_of_allDegree S p 0 N' hroot' hstart' hdistinct'
      hheight' hcopy' hdegAll'
  · have hdegAll : ∀ l ∈ N, (∃ x, l ++ [x] ∈ N) →
        2 ≤ (N.filter fun l' => l <+: l' ∧ l'.length = l.length + 1).card := by
      intro l hl hex
      by_cases heq : l = [r]
      · subst heq
        exact (hexRoot hex).elim
      · exact hdeg l hl heq hex
    exact makerWinsWithin_of_tree_of_allDegree S p r N hroot hstart hdistinct
      hheight hcopy hdegAll

end MetaMathlibExt.FastVanDerWaerdenGame
