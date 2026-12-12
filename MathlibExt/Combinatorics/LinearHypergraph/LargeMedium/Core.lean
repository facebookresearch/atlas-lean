/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Case21
import MathlibExt.Combinatorics.LinearHypergraph.Counting
import Mathlib.Data.Nat.Choose.Cast

/-!
# Theorem 6.1: the case analysis after the first reordering

Given the split of the non-huge edges by the first reordering into the late edges `G₁` and the
early edges `L₁`, this file applies the second reordering to `L₁` and runs the case analysis of
the proof of Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of
the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (`thm61_after_first`).
All constants are explicit; the black boxes enter as hypotheses about the given vertex type.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset

variable {V : Type*} [DecidableEq V]

/-- The numerical facts used in the case analysis of Theorem 6.1, for $n$ vertices. -/
structure Thm61Numerics (n r₁ r₀ k : ℕ) (β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂ hugeC bigC
    bigC' : ℝ) : Prop where
  hβ : 0 < β
  hγ₁ : 0 < γ₁
  hσ : 0 < σ
  hσ1 : 4 * σ ≤ 1
  hr₁ : 1 ≤ r₁
  hr₀ : 1 ≤ r₀
  hβγ : β ≤ γ₁ / 2
  hγ₁σ : γ₁ ≤ σ / 2
  hγ₂ : γ₂ / 3 ≤ 1 - 3 * σ
  hγ₂0 : 0 ≤ γ₂
  hδ : δ ≤ 1 / 1000
  hδ0 : 0 < δ
  hB₂α : B₂ ≤ 1 + α
  hB₂1 : 1 ≤ B₂
  hB₁ : 0 < B₁
  hv₁₂ : 1 < v₁ + v₂
  hv₂δ : 1 - δ ≤ v₂
  hv₂δ2 : 1 - δ ^ 2 / 5 < v₂
  hv₃ : 1 - v₂ < (1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃) ^ 2 / (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4)
  hhuge : hugeC ≤ σ * n ∧ hugeC ≤ γ₂ / 6 * n ∧ γ₂ * n + hugeC ≤ n
  hroom : hugeC + bigC + n / (β / 5 / 2 * (r₀ : ℝ)) + 1 < σ / 2 * n
  hroomR : bigC' + n / (γ₁ / 2 / 2 * (r₁ : ℝ)) + 1 < γ₂ / 2 * n
  hr₀γ : (r₀ : ℝ) ≤ γ₁ * n
  hr₀β : (r₀ : ℝ) < β * n / 4
  hcols : (1 - c * δ ^ k) * n + 2 * n / ((β / 5) ^ 2 * r₀) + ((1 - τ₃) * n + bigC +
    n / (β / 5 / 2 * (r₀ : ℝ)) + 1) + 1 ≤ (1 - 3 * σ / 2) * n - 1
  hτ₃ : 0 ≤ 1 - τ₃
  hext : B₂ ^ 2 * (1 + δ / 8) * n + B₂ ^ 2 * (1 + 8 / δ) * (1 - 3 * σ) ≤
    (1 + δ) ^ 2 * (1 - 3 * σ) * n
  hsqrt : (1 + δ) * Real.sqrt n < δ * n / 2
  hhugesqrt : Real.sqrt n ≤ β * n / 4
  hr₀sqrt : (r₀ : ℝ) * B₁ < (1 - δ) * Real.sqrt n
  hn2 : 10 / δ ≤ n
  hcδ : 0 ≤ 1 - c * δ ^ k

/-- The edges of the dense set `W₂` are at most $(1 + \delta)\sqrt n$ in Case 2.2. -/
private lemma core_ext_bound {n r B σ δ : ℝ} (hr : 1 ≤ r) (hσ : 4 * σ ≤ 1)
    (hδ : 0 < δ) (hup : (1 - 3 * σ) * (r * (r - 1)) < n)
    (hext : B ^ 2 * (1 + δ / 8) * n + B ^ 2 * (1 + 8 / δ) * (1 - 3 * σ) ≤
      (1 + δ) ^ 2 * (1 - 3 * σ) * n) :
    B * r ≤ (1 + δ) * Real.sqrt n := by
  have hs : 0 < 1 - 3 * σ := by linarith
  have hamgm : 2 * (r - 1) ≤ δ / 8 * (r - 1) ^ 2 + 8 / δ := by
    have h := sq_nonneg (δ / 8 * (r - 1) - 1)
    have e : δ / 8 * (r - 1) ^ 2 + 8 / δ - 2 * (r - 1) = 8 / δ * (δ / 8 * (r - 1) - 1) ^ 2 := by
      field_simp
      ring
    nlinarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hδ.le) h]
  have hr2 : r ^ 2 ≤ (1 + δ / 8) * (r - 1) ^ 2 + (1 + 8 / δ) := by nlinarith
  have hrr : (1 - 3 * σ) * (r - 1) ^ 2 ≤ n := by nlinarith
  have h1 : (1 - 3 * σ) * (B * r) ^ 2 ≤ (1 - 3 * σ) * ((1 + δ) ^ 2 * n) := by
    have h2 : (1 - 3 * σ) * (B * r) ^ 2 ≤
        B ^ 2 * (1 + δ / 8) * ((1 - 3 * σ) * (r - 1) ^ 2) + B ^ 2 * (1 + 8 / δ) * (1 - 3 * σ) := by
      have := mul_le_mul_of_nonneg_left hr2 (mul_nonneg hs.le (sq_nonneg B))
      nlinarith
    have h3 : B ^ 2 * (1 + δ / 8) * ((1 - 3 * σ) * (r - 1) ^ 2) ≤ B ^ 2 * (1 + δ / 8) * n :=
      mul_le_mul_of_nonneg_left hrr (by positivity)
    nlinarith
  have h4 : (B * r) ^ 2 ≤ (1 + δ) ^ 2 * n := le_of_mul_le_mul_left h1 hs
  have h5 : B * r ≤ Real.sqrt ((1 + δ) ^ 2 * n) := Real.le_sqrt_of_sq_le h4
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)] at h5

omit [DecidableEq V] in
/-- A single edge with at least $\delta n/2$ vertices has volume at least $\delta^2/5$. -/
private lemma core_vol_singleton [Fintype V] {e : Finset V} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : 10 / δ ≤ Fintype.card V) (he : δ * Fintype.card V / 2 ≤ #e) :
    δ ^ 2 / 5 ≤ vol ({e} : Finset (Finset V)) := by
  unfold vol
  rw [sum_singleton, Nat.cast_choose_two, Nat.cast_choose_two]
  set N : ℝ := (Fintype.card V : ℝ)
  have hN : 10 / δ ≤ N := hn
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hNδ : 10 ≤ δ * N := by rwa [div_le_iff₀ hδ, mul_comm] at hN
  have hN1 : 0 < N * (N - 1) / 2 := by
    have : 10 ≤ N := le_trans (by rw [le_div_iff₀ hδ]; linarith) hN
    have : 0 < N - 1 := by linarith
    positivity
  rw [le_div_iff₀ hN1]
  have h1 : (δ * N / 2) * (δ * N / 2 - 1) ≤ (#e : ℝ) * (#e - 1) := by
    have h0 : 0 ≤ δ * N / 2 - 1 := by linarith
    exact mul_le_mul he (by linarith) h0 (by linarith)
  nlinarith

/-- Counting the early edges of the second reordering: if $(1 - 3\sigma) r(r - 1) \ge n - 1$
and $p \cdot r(r-1) \le n(n-1)$, then $p \le (1 - 3\sigma) n$. -/
private lemma core_r3_up {p r n : ℕ} {σ : ℝ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (h2 : p * (r * (r - 1)) ≤ n * (n - 1))
    (hcon : (n : ℝ) - 1 ≤ (1 - 3 * σ) * ((r : ℝ) * (r - 1))) : (p : ℝ) ≤ (1 - 3 * σ) * n := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have h2R : (p : ℝ) * (r * (r - 1)) ≤ n * (n - 1) := by
    have := Nat.cast_le (α := ℝ) |>.2 h2
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  have hpos : (0 : ℝ) < r * (r - 1) := by nlinarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hs : 0 < 1 - 3 * σ := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have h3 : (p : ℝ) * (n - 1) ≤ (1 - 3 * σ) * n * (n - 1) := by
    have h4 := mul_le_mul_of_nonneg_left hcon hp0
    have h5 := mul_le_mul_of_nonneg_left h2R hs.le
    nlinarith
  by_contra h
  rw [not_le] at h
  nlinarith

/-- **Theorem 6.1 after the first reordering.** -/
theorem thm61_after_first [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ k : ℕ}
    {β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂ : ℝ}
    (N : Thm61Numerics (Fintype.card V) r₁ r₀ k β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂
      (#(hugeEdges H β)) (#(H.filter fun e => β / 5 * Fintype.card V / 2 < #e))
      (#(H.filter fun e => γ₁ / 2 * Fintype.card V / 2 < #e)))
    (hB₂ : B₂ = 1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4)
    (hv₂ : v₂ = (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 / B₂)
    (hsize : ∀ e ∈ H, r₁ < #e)
    (hmed : ∃ φ : Finset V → ℕ, IsProperEdgeColoring (mediumEdges H r₁ r₀) φ ∧
      IsBoundedColoring (mediumEdges H r₁ r₀) φ γ₁ ∧
      (((mediumEdges H r₁ r₀).image φ).card : ℝ) ≤ γ₁ * Fintype.card V)
    (hR3 : ∀ H'' ⊆ H, (∀ e ∈ H'', r₁ ≤ #e) → ReorderConclusion τ₃ K₃ H'')
    (h51 : ∀ H'' ⊆ H, (∀ e ∈ H'', (1 - 1 / 1000) * Real.sqrt (Fintype.card V) ≤ #e) →
      ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H'' c ∧
        ∀ i, #(colorClass H'' c i) ≤ 2)
    (h65 : ∀ H'' ⊆ H, ∀ r : ℕ, r₁ < r → (r : ℝ) ≤ (1 - δ) * Real.sqrt (Fintype.card V) →
      (∀ e ∈ H'', r ≤ #e ∧ (#e : ℝ) ≤ (1 + α) * r) →
      EdgeColorable H'' ⌊(1 - c * δ ^ k) * Fintype.card V⌋₊)
    {G₁ L₁ : Finset (Finset V)} (hGL : G₁ ∪ L₁ = H \ hugeEdges H β) (hGLd : Disjoint G₁ L₁)
    {rk₁ : Finset V → ℕ} (hrk₁ : Set.InjOn rk₁ G₁)
    (hG₁ : ∀ e ∈ G₁, (predDeg (H \ hugeEdges H β) rk₁ e : ℝ) ≤ γ₂ / 3 * Fintype.card V)
    (hL₁G₁ : ∀ a ∈ L₁, ∀ e ∈ G₁, rk₁ a < rk₁ e)
    (hR2 : ReorderConclusion (3 * σ) 1 L₁)
    (hW₁ : L₁.Nonempty → ∃ W₁ ⊆ H, v₁ ≤ vol W₁ ∧ ∀ e ∈ W₁, ∀ f ∈ L₁, (#e : ℝ) ≤ B₁ * #f) :
    (∃ c, IsTypeAColoring H r₁ r₀ β γ₁ σ c) ∨ ∃ c, IsTypeBColoring H r₁ r₀ β γ₁ δ γ₂ c := by
  classical
  obtain ⟨hβ, hγ₁, hσ, hσ1, hr₁, hr₀, hβγ, hγ₁σ, hγ₂, hγ₂0, hδ, hδ0, hB₂α, hB₂1, hB₁, hv₁₂,
    hv₂δ, hv₂δ2, hv₃, ⟨hhσ, hhγ, hhC⟩, hroom, hroomR, hr₀γ, hr₀β, hcols, hτ₃, hext, hsqrt,
    hhugesqrt, hr₀sqrt, hn2, hcδ⟩ := N
  set hg := hugeEdges H β with hhg
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hL₁H' : L₁ ⊆ H \ hg := hGL ▸ subset_union_right
  have hL₁H : L₁ ⊆ H := hL₁H'.trans sdiff_subset
  have hσ3 : 3 * σ ≤ 1 := by linarith
  obtain ⟨rk₂, hrk₂, hR2'⟩ := hR2
  by_cases hC1 : ∀ e ∈ L₁, (predDeg L₁ rk₂ e : ℝ) ≤ (1 - 3 * σ) * Fintype.card V
  · exact Or.inl (thm61_case1 hH hβ hσ hr₀ hsize hmed hGL hGLd hrk₁ hrk₂ hG₁ hL₁G₁ hC1 hγ₂ hσ3
      hroom hhσ hγ₁σ hr₀γ hr₀β)
  obtain ⟨e₂, he₂, hW2, hvol2, hO1, hO2⟩ := hR2'.resolve_left hC1
  rw [← hB₂] at hW2 hvol2
  rw [show (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 / B₂ = v₂ from hv₂.symm] at hvol2
  set W₂ := L₁.filter fun f => rk₂ f ≤ rk₂ e₂ ∧ (f.card : ℝ) ≤ B₂ * e₂.card with hW₂
  set L₂ := L₁.filter fun f => rk₂ f ≤ rk₂ e₂ with hL₂
  set G₂ := L₁.filter fun f => rk₂ e₂ < rk₂ f with hG₂
  set r₃ := e₂.card with hr₃
  have hL₂G₂ : L₂ ∪ G₂ = L₁ := by
    rw [hL₂, hG₂, ← filter_or]
    exact filter_true_of_mem fun f _ => le_or_gt _ _
  have hL₂G₂d : Disjoint L₂ G₂ := disjoint_filter.2 fun f _ h1 h2 => absurd h1 (not_le.2 h2)
  have hW₂L₂ : W₂ ⊆ L₂ := fun f hf => mem_filter.2 ⟨(mem_filter.1 hf).1, (mem_filter.1 hf).2.1⟩
  have hL₂size : ∀ f ∈ L₂, r₃ ≤ #f := fun f hf =>
    hO2 e₂ he₂ f (mem_filter.1 hf).1 (mem_filter.1 hf).2 le_rfl
  have hr₃1 : r₁ < r₃ := hsize e₂ (hL₁H he₂)
  have hG₂deg : ∀ e ∈ G₂, (predDeg L₁ rk₂ e : ℝ) ≤ (1 - 3 * σ) * Fintype.card V := fun e he =>
    hO1 e (mem_filter.1 he).1 (mem_filter.1 he).2
  have hL₂G₂r : ∀ a ∈ L₂, ∀ e ∈ G₂, rk₂ a < rk₂ e := fun a ha e he =>
    lt_of_le_of_lt (mem_filter.1 ha).2 (mem_filter.1 he).2
  -- `e₂` is not too large
  have hr₃up : (1 - 3 * σ) * ((r₃ : ℝ) * (r₃ - 1)) < Fintype.card V - 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    apply hC1
    intro f hf
    by_cases hfr : rk₂ e₂ < rk₂ f
    · exact hO1 f hf hfr
    have hsub : (L₁.filter fun g => g ≠ f ∧ (g ∩ f).Nonempty ∧ rk₂ g < rk₂ f) ⊆
        H.filter fun e => r₃ ≤ #e := fun g hg => by
      rw [mem_filter] at hg ⊢
      exact ⟨hL₁H hg.1, hL₂size g (mem_filter.2 ⟨hg.1, (hg.2.2.2.trans_le (not_lt.1 hfr)).le⟩)⟩
    exact core_r3_up (by omega) (card_le_univ e₂)
      ((Nat.mul_le_mul_right _ (card_le_card hsub)).trans (IsLinear.card_filter_mul_le hH r₃))
      hcon
  have hWH : W₂ ⊆ H := (filter_subset _ _).trans hL₁H
  have hW₂size : ∀ e ∈ W₂, r₃ ≤ #e ∧ (#e : ℝ) ≤ B₂ * r₃ := fun e he =>
    ⟨hL₂size e (hW₂L₂ he), (mem_filter.1 he).2.2⟩
  have hsq0 : 0 ≤ Real.sqrt (Fintype.card V) := Real.sqrt_nonneg _
  by_cases hcase : (r₃ : ℝ) < (1 - δ) * Real.sqrt (Fintype.card V)
  · -- Case 2.1
    left
    have hW₂c := h65 W₂ hWH r₃ hr₃1 hcase.le fun e he => ⟨(hW₂size e he).1,
      le_trans (hW₂size e he).2 (mul_le_mul_of_nonneg_right hB₂α (Nat.cast_nonneg _))⟩
    have hH3 : (L₂ \ W₂) ∪ hg ⊆ H :=
      union_subset (sdiff_subset.trans ((filter_subset _ _).trans hL₁H)) hugeEdges_subset
    have hR3' := hR3 _ hH3 fun e he => (hsize e (hH3 he)).le
    set x : ℝ := (1 - τ₃) * Fintype.card V +
      #(H.filter fun e => β / 5 * Fintype.card V / 2 < #e) +
      Fintype.card V / (β / 5 / 2 * (r₀ : ℝ)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hM : x < ((⌈x⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil x]
    have hcols' : (⌊(1 - c * δ ^ k) * Fintype.card V⌋₊ : ℝ) +
        2 * Fintype.card V / ((β / 5) ^ 2 * r₀) + ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤
        ⌈(1 - 3 * σ / 2) * Fintype.card V⌉₊ - 1 := by
      have h1 := Nat.floor_le (mul_nonneg hcδ hn0)
      have h2 := Nat.ceil_lt_add_one hx0
      have h3 := Nat.le_ceil ((1 - 3 * σ / 2) * Fintype.card V)
      push_cast
      linarith
    exact thm61_case21 hH hβ hσ hr₀ hsize hmed hGL hGLd hL₂G₂ hL₂G₂d hW₂L₂ hrk₁
      (hrk₂.mono (filter_subset _ _)) hG₁ hL₁G₁ hG₂deg hL₂G₂r hW₂c hvol2 hR3' hv₃ hM hcols'
      hγ₂ hσ3 hroom hhσ hγ₁σ hr₀γ hr₀β
  -- Case 2.2
  right
  rw [not_lt] at hcase
  have hr₃1' : (1 : ℝ) ≤ r₃ := by exact_mod_cast (show 1 ≤ r₃ by omega)
  have hBr : B₂ * r₃ ≤ (1 + δ) * Real.sqrt (Fintype.card V) :=
    core_ext_bound hr₃1' hσ1 hδ0 (by linarith) hext
  have hWex : W₂ ⊆ extremalEdges H δ := fun e he => by
    refine mem_filter.2 ⟨hWH he, abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
    · have h1 := (hW₂size e he).2
      linarith
    · have h1 : (r₃ : ℝ) ≤ #e := by exact_mod_cast (hW₂size e he).1
      linarith
  have hvol : 1 - δ ≤ vol (extremalEdges H δ) := by
    have := vol_mono hWex
    linarith
  have hsmall : ∀ e ∈ H, (#e : ℝ) < δ * Fintype.card V / 2 := by
    intro e he
    by_contra hlt
    rw [not_lt] at hlt
    by_cases heW : e ∈ W₂
    · have := (hW₂size e heW).2
      linarith
    · have h1 := core_vol_singleton (e := e) hδ0 (by linarith) hn2 hlt
      have h2 : vol W₂ + vol ({e} : Finset (Finset V)) ≤ 1 := by
        rw [← vol_union (disjoint_singleton_right.2 heW)]
        exact hH.vol_le_one (union_subset hWH (singleton_subset_iff.2 he))
      linarith
  have hmedG₁ : mediumEdges H r₁ r₀ ⊆ G₁ := by
    obtain ⟨W₁, hW₁H, hv₁W, hW₁L⟩ := hW₁ ⟨e₂, he₂⟩
    obtain ⟨e, he12⟩ : (W₁ ∩ W₂).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
      have h1 : vol (W₁ ∪ W₂) ≤ 1 := hH.vol_le_one (union_subset hW₁H hWH)
      rw [vol_union hne] at h1
      linarith
    obtain ⟨he1, he2⟩ := mem_inter.1 he12
    have he1' : (1 - δ) * Real.sqrt (Fintype.card V) ≤ #e := by
      have : (r₃ : ℝ) ≤ #e := by exact_mod_cast (hW₂size e he2).1
      linarith
    intro m hm
    have hmH := (mem_filter.1 hm).1
    have hm0 := (mem_filter.1 hm).2.2
    have hmnh : m ∉ hg := fun h => by
      have := (mem_filter.1 h).2
      have : (#m : ℝ) ≤ r₀ := by exact_mod_cast hm0
      linarith
    have : m ∈ G₁ ∪ L₁ := hGL ▸ mem_sdiff.2 ⟨hmH, hmnh⟩
    refine (mem_union.1 this).resolve_right fun hmL => ?_
    have h1 := hW₁L e he1 m hmL
    have h2 : (#m : ℝ) ≤ r₀ := by exact_mod_cast hm0
    have h3 := mul_le_mul_of_nonneg_left h2 hB₁.le
    linarith only [h1, h3, he1', hr₀sqrt, mul_comm (r₀ : ℝ) B₁]
  have hP : L₂ ∪ hg ⊆ H := union_subset ((filter_subset _ _).trans hL₁H) hugeEdges_subset
  obtain ⟨φ₁, hφ₁p, hφ₁c⟩ := h51 _ hP fun e he => by
    rcases mem_union.1 he with h | h
    · have h1 : (r₃ : ℝ) ≤ #e := by exact_mod_cast hL₂size e h
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) - 1 / 1000 ≤ 1 - δ) hsq0
      linarith only [h1, h2, hcase]
    · have h1 := (mem_filter.1 h).2
      have h2 := mul_le_of_le_one_left hsq0 (by norm_num : (1 : ℝ) - 1 / 1000 ≤ 1)
      linarith only [h1, h2, hhugesqrt]
  exact thm61_case22 hH hβ hγ₁ hσ hr₁ hr₀ hβγ hsize hvol hsmall hGL hGLd hL₂G₂ hL₂G₂d hmedG₁
    hrk₁ (hrk₂.mono (filter_subset _ _)) hG₁ hL₁G₁ hG₂deg hL₂G₂r φ₁ hφ₁p hφ₁c hhσ hhγ
    (by linarith) hroomR hhC hγ₂0

/-- **Theorem 6.1 for one hypergraph.** With the black boxes given as hypotheses about the
vertex type, the first reordering splits the non-huge edges and `thm61_after_first` finishes. -/
theorem thm61_core [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r₁ r₀ k : ℕ}
    {β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂ : ℝ}
    (N : Thm61Numerics (Fintype.card V) r₁ r₀ k β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂
      (#(hugeEdges H β)) (#(H.filter fun e => β / 5 * Fintype.card V / 2 < #e))
      (#(H.filter fun e => γ₁ / 2 * Fintype.card V / 2 < #e)))
    (hB₁ : B₁ = 1 + 3 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) * (1 / γ₂ ^ 2) ^ 4)
    (hv₁ : v₁ = (1 - (1 - γ₂ / 3) - 7 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) / (1 / γ₂ ^ 2)) ^ 2 / B₁)
    (hB₂ : B₂ = 1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4)
    (hv₂ : v₂ = (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 / B₂)
    (hsize : ∀ e ∈ H, r₁ < #e)
    (hmed : ∃ φ : Finset V → ℕ, IsProperEdgeColoring (mediumEdges H r₁ r₀) φ ∧
      IsBoundedColoring (mediumEdges H r₁ r₀) φ γ₁ ∧
      (((mediumEdges H r₁ r₀).image φ).card : ℝ) ≤ γ₁ * Fintype.card V)
    (hR1 : ∀ H'' ⊆ H, (∀ e ∈ H'', r₁ ≤ #e) → ReorderConclusion (1 - γ₂ / 3) (1 / γ₂ ^ 2) H'')
    (hR2 : ∀ H'' ⊆ H, (∀ e ∈ H'', r₁ ≤ #e) → ReorderConclusion (3 * σ) 1 H'')
    (hR3 : ∀ H'' ⊆ H, (∀ e ∈ H'', r₁ ≤ #e) → ReorderConclusion τ₃ K₃ H'')
    (h51 : ∀ H'' ⊆ H, (∀ e ∈ H'', (1 - 1 / 1000) * Real.sqrt (Fintype.card V) ≤ #e) →
      ∃ c : Finset V → Fin (Fintype.card V), IsProperEdgeColoring H'' c ∧
        ∀ i, #(colorClass H'' c i) ≤ 2)
    (h65 : ∀ H'' ⊆ H, ∀ r : ℕ, r₁ < r → (r : ℝ) ≤ (1 - δ) * Real.sqrt (Fintype.card V) →
      (∀ e ∈ H'', r ≤ #e ∧ (#e : ℝ) ≤ (1 + α) * r) →
      EdgeColorable H'' ⌊(1 - c * δ ^ k) * Fintype.card V⌋₊) :
    (∃ c, IsTypeAColoring H r₁ r₀ β γ₁ σ c) ∨ ∃ c, IsTypeBColoring H r₁ r₀ β γ₁ δ γ₂ c := by
  classical
  set hg := hugeEdges H β with hhg
  have hH'H : H \ hg ⊆ H := sdiff_subset
  have hsz : ∀ L ⊆ H, ∀ e ∈ L, r₁ ≤ #e := fun L hL e he => (hsize e (hL he)).le
  have hτ : ∀ x : ℝ, (1 - (1 - γ₂ / 3)) * x = γ₂ / 3 * x := fun x => by ring
  obtain ⟨rk₁, hrk₁, hA | ⟨e₁, he₁, -, hvol1, hO1, hO2⟩⟩ := hR1 _ hH'H (hsz _ hH'H)
  · refine thm61_after_first hH N hB₂ hv₂ hsize hmed hR3 h51 h65 (G₁ := H \ hg) (L₁ := ∅)
      (union_empty _) (disjoint_empty_right _) hrk₁ (fun e he => (hτ _) ▸ hA e he)
      (fun a ha => absurd ha (notMem_empty a)) (hR2 ∅ (empty_subset _) (by simp))
      fun h => absurd h (not_nonempty_empty)
  rw [← hB₁] at hvol1
  rw [show (1 - (1 - γ₂ / 3) - 7 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) / (1 / γ₂ ^ 2)) ^ 2 / B₁ = v₁
    from hv₁.symm] at hvol1
  set G₁ := (H \ hg).filter fun f => rk₁ e₁ < rk₁ f with hG₁
  set L₁ := (H \ hg).filter fun f => rk₁ f ≤ rk₁ e₁ with hL₁
  have hGL : G₁ ∪ L₁ = H \ hg := by
    rw [hG₁, hL₁, ← filter_or]
    exact filter_true_of_mem fun f _ => (lt_or_ge _ _)
  have hGLd : Disjoint G₁ L₁ := disjoint_filter.2 fun f _ h1 h2 => absurd h2 (not_le.2 h1)
  have hL₁H : L₁ ⊆ H := (filter_subset _ _).trans hH'H
  refine thm61_after_first hH N hB₂ hv₂ hsize hmed hR3 h51 h65 hGL hGLd
    (hrk₁.mono (filter_subset _ _)) (fun e he => (hτ _) ▸ hO1 e (mem_filter.1 he).1
      (mem_filter.1 he).2) (fun a ha e he => lt_of_le_of_lt (mem_filter.1 ha).2
      (mem_filter.1 he).2) (hR2 L₁ hL₁H (hsz _ hL₁H)) fun _ => ⟨_, (filter_subset _ _).trans hH'H,
      hvol1, fun e he f hf => ?_⟩
  have h1 := (mem_filter.1 he).2.2
  have h2 : e₁.card ≤ f.card := hO2 e₁ he₁ f (mem_filter.1 hf).1 (mem_filter.1 hf).2 le_rfl
  have h2' : (e₁.card : ℝ) ≤ f.card := by exact_mod_cast h2
  have hB0 : 0 ≤ B₁ := N.hB₁.le
  exact h1.trans (mul_le_mul_of_nonneg_left h2' hB0)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
