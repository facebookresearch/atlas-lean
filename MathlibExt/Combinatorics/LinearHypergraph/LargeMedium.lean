/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Core
public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.Medium
public import MathlibExt.Combinatorics.LinearHypergraph.LargeMedium.AlmostUniform
public import MathlibExt.Combinatorics.LinearHypergraph.LargeEdges
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Theorem 6.1: colouring large and medium edges

Theorem 6.1 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618: every linear hypergraph whose
edges are all larger than $r_1$ has a Type A or a Type B colouring, for the hierarchy of
constants of `Thm61Statement`.

The proof follows the paper's three reorderings (`thm61_core`). Corollary 6.5 enters in the
weaker form `Cor65ConstStatement c k` (with $(1 - c\zeta^k) n$ colours instead of
$(1 - \zeta/500) n$), which the hierarchy absorbs: in Case 2.1 the third reordering uses
$\tau_3 = 1 - c\delta^k/16$ and $K_3 = 224/(c\delta^k)$, and $\sigma \le c\delta^k/4$.

## Main results

* `thm_6_1_of_cor65`: Theorem 6.1 from Corollary 6.5 with any constants $0 < c \le 1$, $k$,
  and Theorem 4.6′.
* `thm_6_1`: Theorem 6.1 from Theorem 6.4 in the form `Thm64ConstStatement (1/10^9) 3` and
  Theorem 4.6′.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Filter Topology

/-- The numerical facts of Theorem 6.1 from simple threshold conditions. -/
private lemma thm61_numerics {n r₁ r₀ k : ℕ}
    {β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂ hugeC bigC bigC' : ℝ}
    (hβ : 0 < β) (hγ₁ : 0 < γ₁) (hσ : 0 < σ) (hσ1 : 4 * σ ≤ 1) (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀)
    (hβγ : β ≤ γ₁ / 2) (hγ₁σ : γ₁ ≤ σ / 2) (hγ₂ : γ₂ / 3 ≤ 1 - 3 * σ) (hγ₂0 : 0 < γ₂)
    (hδ : δ ≤ 1 / 1000) (hδ0 : 0 < δ) (hB₂α : B₂ ≤ 1 + α) (hB₂1 : 1 ≤ B₂)
    (hB₁ : 0 < B₁) (hv₁₂ : 1 < v₁ + v₂) (hv₂δ2 : 1 - δ ^ 2 / 5 < v₂)
    (hv₃ : 1 - v₂ < (1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃) ^ 2 /
      (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4))
    (hε0 : 0 < c * δ ^ k) (hcδ : c * δ ^ k ≤ 1) (hτ₃ : 1 - τ₃ = c * δ ^ k / 16)
    (hσε : σ ≤ c * δ ^ k / 4)
    (hhC : hugeC ≤ 8 / β) (hbC : bigC ≤ 20 / β) (hbC' : bigC' ≤ 8 / γ₁)
    (hr₁γ : 16 / (γ₁ * γ₂) ≤ r₁) (hr₀a : 40 / (β * σ) ≤ r₀)
    (hr₀b : 800 / (β ^ 2 * (c * δ ^ k)) ≤ r₀) (hr₀c : 160 / (β * (c * δ ^ k)) ≤ r₀)
    (n1 : 8 / β ≤ σ * n) (n2 : 8 / β ≤ γ₂ / 6 * n) (n3 : 8 / β ≤ (1 - γ₂) * n)
    (n4 : 8 / β + 20 / β + 1 < σ / 4 * n) (n5 : 8 / γ₁ + 1 < γ₂ / 4 * n)
    (n6 : (r₀ : ℝ) < β * n / 4) (n8 : 20 / β + 3 ≤ 7 / 16 * (c * δ ^ k) * n)
    (n9 : B₂ ^ 2 * (1 + 8 / δ) * (1 - 3 * σ) ≤
      ((1 + δ) ^ 2 * (1 - 3 * σ) - B₂ ^ 2 * (1 + δ / 8)) * n)
    (n10 : 10 / δ ≤ n) (s1 : 2 * (1 + δ) / δ + 1 ≤ Real.sqrt n) (s2 : 4 / β ≤ Real.sqrt n)
    (s3 : r₀ * B₁ / (1 - δ) + 1 ≤ Real.sqrt n) :
    Thm61Numerics n r₁ r₀ k β γ₁ σ δ γ₂ c α τ₃ K₃ B₁ B₂ v₁ v₂ hugeC bigC bigC' := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr₀R : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hr₁R : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  -- the four `n / (·)` terms
  have hdσ : (n : ℝ) / (β / 5 / 2 * r₀) ≤ σ / 4 * n := by
    have h1 : 40 ≤ β * σ * r₀ := by
      rw [div_le_iff₀ (by positivity)] at hr₀a
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : σ / 4 * n * (β / 5 / 2 * r₀) = n * (β * σ * r₀ / 40) := by ring
    rw [this]
    exact le_mul_of_one_le_right hn0 (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hdγ : (n : ℝ) / (γ₁ / 2 / 2 * r₁) ≤ γ₂ / 4 * n := by
    have h1 : 16 ≤ γ₁ * γ₂ * r₁ := by
      rw [div_le_iff₀ (by positivity)] at hr₁γ
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : γ₂ / 4 * n * (γ₁ / 2 / 2 * r₁) = n * (γ₁ * γ₂ * r₁ / 16) := by ring
    rw [this]
    exact le_mul_of_one_le_right hn0 (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hdε1 : 2 * (n : ℝ) / ((β / 5) ^ 2 * r₀) ≤ c * δ ^ k / 16 * n := by
    have h1 : 800 ≤ β ^ 2 * (c * δ ^ k) * r₀ := by
      rw [div_le_iff₀ (by positivity)] at hr₀b
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : c * δ ^ k / 16 * n * ((β / 5) ^ 2 * r₀) = 2 * n * (β ^ 2 * (c * δ ^ k) * r₀ / 800) := by
      ring
    rw [this]
    exact le_mul_of_one_le_right (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hdε2 : (n : ℝ) / (β / 5 / 2 * r₀) ≤ c * δ ^ k / 16 * n := by
    have h1 : 160 ≤ β * (c * δ ^ k) * r₀ := by
      rw [div_le_iff₀ (by positivity)] at hr₀c
      linarith
    rw [div_le_iff₀ (by positivity)]
    have : c * δ ^ k / 16 * n * (β / 5 / 2 * r₀) = n * (β * (c * δ ^ k) * r₀ / 160) := by ring
    rw [this]
    exact le_mul_of_one_le_right hn0 (by rw [le_div_iff₀ (by norm_num)]; linarith)
  -- square roots
  have hq := Real.sqrt_nonneg (n : ℝ)
  have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0
  have hqpos : 0 < Real.sqrt n := lt_of_lt_of_le (by positivity) s1
  have hsqrt : (1 + δ) * Real.sqrt n < δ * n / 2 := by
    have h1 := mul_le_mul_of_nonneg_right s1 hq
    have h2 : δ / 2 * ((2 * (1 + δ) / δ + 1) * Real.sqrt n) =
        (1 + δ) * Real.sqrt n + δ / 2 * Real.sqrt n := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ δ / 2)
    rw [hsn, h2] at h3
    have : 0 < δ / 2 * Real.sqrt n := by positivity
    linarith
  have hhs : Real.sqrt n ≤ β * n / 4 := by
    have h1 := mul_le_mul_of_nonneg_right s2 hq
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ β / 4)
    have h2 : β / 4 * (4 / β * Real.sqrt n) = Real.sqrt n := by
      field_simp
    rw [hsn, h2] at h3
    linarith
  have hr₀s : (r₀ : ℝ) * B₁ < (1 - δ) * Real.sqrt n := by
    have h1 := mul_le_mul_of_nonneg_left s3 (by linarith : (0 : ℝ) ≤ 1 - δ)
    have hd : (1 - δ) ≠ 0 := by linarith
    have h2 : (1 - δ) * (r₀ * B₁ / (1 - δ) + 1) = r₀ * B₁ + (1 - δ) := by
      field_simp
    rw [h2] at h1
    linarith
  refine ⟨hβ, hγ₁, hσ, hσ1, hr₁, hr₀, hβγ, hγ₁σ, hγ₂, hγ₂0.le, hδ, hδ0, hB₂α, hB₂1, hB₁, hv₁₂,
    ?_, hv₂δ2, hv₃, ⟨by linarith only [hhC, n1], by linarith only [hhC, n2],
      by linarith only [hhC, n3]⟩, by linarith only [hhC, hbC, hdσ, n4],
    by linarith only [hbC', hdγ, n5], ?_, n6, ?_, by linarith only [hτ₃, hε0],
    by linarith only [n9], hsqrt, hhs, hr₀s, n10, by linarith only [hcδ]⟩
  · have h := mul_le_mul_of_nonneg_left hδ hδ0.le
    have : δ ^ 2 / 5 ≤ δ := by linarith only [h, hδ0]
    linarith only [this, hv₂δ2]
  · have : β * n / 4 ≤ γ₁ * n := by
      have h := mul_le_mul_of_nonneg_right hβγ hn0
      linarith only [h, mul_nonneg hγ₁.le hn0]
    linarith only [this, n6]
  · have h1 : (1 - τ₃) * n = c * δ ^ k / 16 * n := by rw [hτ₃]
    have h2 : 3 * σ / 2 * n ≤ 3 * (c * δ ^ k) / 8 * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0
    linarith only [h1, h2, hdε1, hdε2, hbC, n8]

/-- Theorem 6.1 for one hypergraph, with all thresholds met. -/
private lemma thm61_at {V : Type} [Fintype V] [DecidableEq V] {H : Finset (Finset V)}
    (hH : IsLinear H) {r₁ r₀ a k : ℕ} {c γ₂ δ σ γ₁ β B₁ v₁ τ₃ K₃ : ℝ}
    (hsize : ∀ e ∈ H, r₁ < #e) (hc0 : 0 < c) (hβ0 : 0 < β) (hγ₁0 : 0 < γ₁) (hσ0 : 0 < σ)
    (hσ9 : σ ≤ 1 / 9) (hr₁ : 1 ≤ r₁) (hr₀ : 1 ≤ r₀) (hβγ : β ≤ γ₁ / 2) (hγ₁σ : γ₁ ≤ σ / 2)
    (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ < 1 / 50) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 1000) (hB₁0 : 0 < B₁)
    (hS2 : 1 - v₁ < (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 /
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4))
    (hS3 : 1 - (1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃) ^ 2 / (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4) <
      (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 / (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4))
    (hS4 : 1 - δ ^ 2 / 5 < (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 /
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4))
    (hS5 : 0 < (1 + δ) ^ 2 * (1 - 3 * σ) -
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + δ / 8))
    (hε0 : 0 < c * δ ^ k) (hε1 : c * δ ^ k ≤ 1) (hτ₃ : τ₃ = 1 - c * δ ^ k / 16)
    (hσε : σ ≤ c * δ ^ k / 4) (hqγ : 16 / (γ₁ * γ₂) ≤ (r₁ : ℝ))
    (hr₀a : 40 / (β * σ) ≤ (r₀ : ℝ)) (hr₀b : 800 / (β ^ 2 * (c * δ ^ k)) ≤ (r₀ : ℝ))
    (hr₀c : 160 / (β * (c * δ ^ k)) ≤ (r₀ : ℝ)) (hn14 : 10 ^ 14 ≤ Fintype.card V)
    (hqa : a ≤ r₁)
    (t1 : (8 / β) / σ ≤ (Fintype.card V : ℝ)) (t2 : (8 / β) / (γ₂ / 6) ≤ (Fintype.card V : ℝ))
    (t3 : (8 / β) / (1 - γ₂) ≤ (Fintype.card V : ℝ))
    (t4 : (8 / β + 20 / β + 1 + 1) / (σ / 4) ≤ (Fintype.card V : ℝ))
    (t5 : (8 / γ₁ + 1 + 1) / (γ₂ / 4) ≤ (Fintype.card V : ℝ))
    (t6 : ((r₀ : ℝ) + 1) / (β / 4) ≤ (Fintype.card V : ℝ))
    (t8 : (20 / β + 3) / (7 / 16 * (c * δ ^ k)) ≤ (Fintype.card V : ℝ))
    (t9 : (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + 8 / δ) * (1 - 3 * σ) /
      ((1 + δ) ^ 2 * (1 - 3 * σ) - (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + δ / 8)) ≤
      (Fintype.card V : ℝ))
    (t10 : 10 / δ ≤ (Fintype.card V : ℝ))
    (tc1 : (2 + β / 4) / (β / 4) ^ 2 ≤ (Fintype.card V : ℝ))
    (tc2 : (2 + β / 5 / 2) / (β / 5 / 2) ^ 2 ≤ (Fintype.card V : ℝ))
    (tc3 : (2 + γ₁ / 2 / 2) / (γ₁ / 2 / 2) ^ 2 ≤ (Fintype.card V : ℝ))
    (sq1 : 2 * (1 + δ) / δ + 1 ≤ Real.sqrt (Fintype.card V))
    (sq2 : 4 / β ≤ Real.sqrt (Fintype.card V))
    (sq3 : r₀ * B₁ / (1 - δ) + 1 ≤ Real.sqrt (Fintype.card V))
    (hB₁ : B₁ = 1 + 3 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) * (1 / γ₂ ^ 2) ^ 4)
    (hv₁ : v₁ = (1 - (1 - γ₂ / 3) - 7 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) / (1 / γ₂ ^ 2)) ^ 2 / B₁)
    (hR1 : ∀ H'' : Finset (Finset V), IsLinear H'' → (∀ e ∈ H'', r₁ ≤ #e) →
      ReorderConclusion (1 - γ₂ / 3) (1 / γ₂ ^ 2) H'')
    (hR2 : ∀ H'' : Finset (Finset V), IsLinear H'' → (∀ e ∈ H'', r₁ ≤ #e) →
      ReorderConclusion (3 * σ) 1 H'')
    (hR3 : ∀ H'' : Finset (Finset V), IsLinear H'' → (∀ e ∈ H'', r₁ ≤ #e) →
      ReorderConclusion τ₃ K₃ H'')
    (h610 : ∀ H'' : Finset (Finset V), IsLinear H'' → (∀ e ∈ H'', r₁ ≤ #e ∧ #e ≤ r₀) →
      ∃ φ : Finset V → ℕ, IsProperEdgeColoring H'' φ ∧ IsBoundedColoring H'' φ γ₁ ∧
        ((H''.image φ).card : ℝ) ≤ γ₁ * Fintype.card V)
    (h65 : ∀ r : ℕ, a ≤ r → (r : ℝ) ≤ (1 - δ) * Real.sqrt (Fintype.card V) →
      ∀ H'' : Finset (Finset V), IsLinear H'' →
      (∀ e ∈ H'', r ≤ #e ∧ (#e : ℝ) ≤ (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ)) * r) →
      EdgeColorable H'' ⌊(1 - c * δ ^ k) * Fintype.card V⌋₊) :
    (∃ c, IsTypeAColoring H r₁ r₀ β γ₁ σ c) ∨ ∃ c, IsTypeBColoring H r₁ r₀ β γ₁ δ γ₂ c := by
  have hσ4 : (0 : ℝ) < σ / 4 := by positivity
  have hβ4 : (0 : ℝ) < β / 4 := by positivity
  have hgap0 : (0 : ℝ) < (1 + δ) ^ 2 * (1 - 3 * σ) -
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + δ / 8) := hS5
  have n4 := (div_le_iff₀' hσ4).1 t4
  have n5 := (div_le_iff₀' (by positivity : (0 : ℝ) < γ₂ / 4)).1 t5
  have n6 := (div_le_iff₀' hβ4).1 t6
  -- counting large edges
  have hcnt1 : (#(hugeEdges H β) : ℝ) ≤ 8 / β := by
    have h := IsLinear.card_filter_le_two_div hH hβ4 ((div_le_iff₀' (by positivity)).1 tc1)
    have heq : hugeEdges H β = H.filter fun e => β / 4 * (Fintype.card V : ℝ) ≤ #e :=
      filter_congr fun e _ => by rw [show β * (Fintype.card V : ℝ) / 4 = β / 4 * Fintype.card V
        by ring]
    rw [heq]
    exact h.trans_eq (by ring)
  have hcnt2 : (#(H.filter fun e => β / 5 * (Fintype.card V : ℝ) / 2 < #e) : ℝ) ≤ 20 / β := by
    have h := IsLinear.card_filter_lt_le hH (by positivity : (0 : ℝ) < β / 5 / 2)
      ((div_le_iff₀' (by positivity)).1 tc2)
    have heq : (H.filter fun e => β / 5 * (Fintype.card V : ℝ) / 2 < #e) =
        H.filter fun e => β / 5 / 2 * (Fintype.card V : ℝ) < #e :=
      filter_congr fun e _ => by rw [show β / 5 * (Fintype.card V : ℝ) / 2 =
        β / 5 / 2 * Fintype.card V by ring]
    rw [heq]
    exact h.trans_eq (by ring)
  have hcnt3 : (#(H.filter fun e => γ₁ / 2 * (Fintype.card V : ℝ) / 2 < #e) : ℝ) ≤
      8 / γ₁ := by
    have h := IsLinear.card_filter_lt_le hH (by positivity : (0 : ℝ) < γ₁ / 2 / 2)
      ((div_le_iff₀' (by positivity)).1 tc3)
    have heq : (H.filter fun e => γ₁ / 2 * (Fintype.card V : ℝ) / 2 < #e) =
        H.filter fun e => γ₁ / 2 / 2 * (Fintype.card V : ℝ) < #e :=
      filter_congr fun e _ => by rw [show γ₁ / 2 * (Fintype.card V : ℝ) / 2 =
        γ₁ / 2 / 2 * Fintype.card V by ring]
    rw [heq]
    exact h.trans_eq (by ring)
  have hB₂1 : 1 ≤ 1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4 := by
    have h3 : 0 ≤ 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4 := by positivity
    linarith
  have N := thm61_numerics (n := Fintype.card V) (r₁ := r₁) (r₀ := r₀) (k := k)
    (α := 3 * (3 * σ) ^ (1 / 4 : ℝ)) (τ₃ := τ₃) (K₃ := K₃) (B₁ := B₁)
    (B₂ := 1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) (v₁ := v₁)
    (v₂ := (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 /
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4))
    hβ0 hγ₁0 hσ0 (by linarith) hr₁ hr₀ hβγ hγ₁σ (by linarith) hγ₂0 hδ1.le hδ0
    (by norm_num) hB₂1 hB₁0 (by linarith) hS4 (by linarith) hε0 hε1 (by rw [hτ₃]; ring) hσε
    hcnt1 hcnt2 hcnt3 hqγ hr₀a hr₀b hr₀c ((div_le_iff₀' hσ0).1 t1)
    ((div_le_iff₀' (by positivity)).1 t2) ((div_le_iff₀' (by linarith)).1 t3) (by linarith)
    (by linarith) (by linarith) ((div_le_iff₀' (by positivity)).1 t8)
    ((div_le_iff₀' hgap0).1 t9) t10 sq1 sq2 sq3
  exact thm61_core hH N hB₁ hv₁ rfl rfl hsize
    (h610 (mediumEdges H r₁ r₀) (hH.mono (filter_subset _ _))
      fun e he => ⟨(mem_filter.1 he).2.1.le, (mem_filter.1 he).2.2⟩)
    (fun H'' hsub hsz => hR1 H'' (hH.mono hsub) hsz)
    (fun H'' hsub hsz => hR2 H'' (hH.mono hsub) hsz)
    (fun H'' hsub hsz => hR3 H'' (hH.mono hsub) hsz)
    (fun H'' hsub hsz => exists_coloring_of_forall_sqrt_le_card_aux hn14 rfl (hH.mono hsub) hsz)
    fun H'' hsub r hr hrδ hsz => h65 r (hqa.trans hr.le) hrδ H'' (hH.mono hsub) hsz

/-- **Theorem 6.1 from Corollary 6.5 with constants $c$ and $k$.** Let $0 < c \le 1$ and
$k \in \mathbb N$. Assume Corollary 6.5 in the following form: for every $\zeta \in (0, 1)$,
every sufficiently small $\alpha > 0$ and all pairs $(n, r)$ of sufficiently large integers with
$r \le (1 - \zeta)\sqrt n$, every linear hypergraph on $n$ vertices all of whose edges have
between $r$ and $(1 + \alpha) r$ vertices has a proper edge colouring with
$\lfloor (1 - c\zeta^k) n \rfloor$ colours. The paper's Corollary 6.5 is the case $c = 1/500$,
$k = 1$.
Assume also Theorem 4.6′ in the following form: for every $\alpha \in (0, 1)$, every integer
$r \ge 2$ and every sufficiently large $n$, if $H$ is a linear hypergraph on $n$ vertices whose
edges have at most $r$ vertices, $D \ge \sqrt n$ is an integer with $d_H(v) \le D$ for every
vertex $v$, $C$ is a finite set of at least $(1 + \alpha) D$ colours, and every edge $e$ has a
set $C(e) \subseteq C$ of at most $\alpha D/2$ forbidden colours, then $H$ has a proper edge
colouring $\varphi$ with colours in $C$ and $\varphi(e) \notin C(e)$ for every edge $e$.

Then Theorem 6.1 holds: for every sufficiently small $\gamma_2 > 0$, then every sufficiently
small $\delta > 0$, then every sufficiently small $\sigma > 0$, then every sufficiently small
$\gamma_1 > 0$, then all pairs $(r_1, \beta)$ with $r_1$ a sufficiently large integer and
$\beta > 0$ sufficiently small, then every sufficiently large integer $r_0$, and then every
sufficiently large $n$ (the paper's hierarchy $0 < 1/n_0 \ll 1/r_0 \ll 1/r_1, \beta \ll \gamma_1
\ll \sigma \ll \delta \ll \gamma_2 \ll 1$), every linear hypergraph $H$ on $n$ vertices all of
whose edges have more than $r_1$ vertices has a Type A colouring or a Type B colouring.

Here a hypergraph is linear if any two distinct edges share at most one vertex, and an edge
colouring is proper if distinct intersecting edges get distinct colours. Let
$H_{\mathrm{huge}} = \{e \in H : |e| \ge \beta n/4\}$,
$H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$ and
$H_{\mathrm{ex}} = \{e \in H : \bigl||e| - \sqrt n\bigr| \le \delta \sqrt n\}$; a colour covers
the vertices of the edges of $H$ that have it, and
$\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} / \binom{n}{2}$. A Type A colouring is a proper
edge colouring $\varphi$ of $H$ with colours in $\{0, \dots, n - 1\}$ that uses at most
$(1 - \sigma) n$ colours on $H$ such that (i) no other edge of $H$ has the colour of a huge
edge, and for some set $C_{\mathrm{med}}$ of at most $\gamma_1 n$ colours, (ii) every medium
edge has a colour in $C_{\mathrm{med}}$ and every colour in $C_{\mathrm{med}}$ covers at most
$\gamma_1 n$ vertices, and (iii) every colour outside $C_{\mathrm{med}}$ that no huge edge has
covers at most $\beta n$ vertices. A Type B colouring is a proper edge colouring
$\varphi$ of $H$ with colours in $\{0, \dots, n - 1\}$ such that
$\mathrm{vol}(H_{\mathrm{ex}}) \ge 1 - \delta$ (a condition on $H$ alone), (i) the colour of
every huge edge covers at most $\delta n$ vertices, and (ii) and (iii) hold for some set
$C_{\mathrm{med}}$ of at most $\gamma_2 n$ colours.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Theorem 6.1. -/
theorem thm_6_1_of_cor65 {c : ℝ} {k : ℕ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (h65 : Cor65ConstStatement c k) (h46 : Thm46wStatement) : Thm61Statement := by
  have h62 := lemma_6_2
  have h610 := prop_6_10 h46
  unfold Thm61Statement
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 50 by norm_num)] with γ₂ hγ₂
  obtain ⟨hγ₂0, hγ₂1⟩ := hγ₂
  -- the first reordering
  have hs₁ : (1 - γ₂ / 3) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  have hs₁0 : 0 ≤ (1 - γ₂ / 3) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hpre₁ : 0 < 1 - (1 - γ₂ / 3) - 7 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) / (1 / γ₂ ^ 2) := by
    rw [div_div_eq_mul_div, div_one]
    have h1 : 7 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) * γ₂ ^ 2 ≤ 7 * γ₂ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hs₁ (sq_nonneg γ₂)
      linarith
    have h2 : 7 * γ₂ ^ 2 < γ₂ / 3 := by nlinarith
    linarith
  have hK₁ : 1 ≤ 1 / γ₂ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith
  have hR1ev := h62 (1 - γ₂ / 3) (1 / γ₂ ^ 2) (by linarith) (by linarith) hK₁ hpre₁
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = 1 + 3 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) * (1 / γ₂ ^ 2) ^ 4 :=
    ⟨_, rfl⟩
  have hB₁0 : 0 < B₁ := by rw [hB₁]; positivity
  obtain ⟨v₁, hv₁⟩ : ∃ v : ℝ,
      v = (1 - (1 - γ₂ / 3) - 7 * (1 - γ₂ / 3) ^ (1 / 4 : ℝ) / (1 / γ₂ ^ 2)) ^ 2 / B₁ :=
    ⟨_, rfl⟩
  have hv₁0 : 0 < v₁ := by rw [hv₁]; exact div_pos (pow_pos hpre₁ 2) hB₁0
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 1000 by norm_num)] with δ hδ
  obtain ⟨hδ0, hδ1⟩ := hδ
  -- the third reordering
  have hε0 : 0 < c * δ ^ k := by positivity
  have hε1 : c * δ ^ k ≤ 1 := by
    have h := mul_le_mul hc1 (pow_le_one₀ (n := k) hδ0.le (by linarith : δ ≤ 1)) (by positivity)
      zero_le_one
    rwa [one_mul] at h
  obtain ⟨τ₃, hτ₃⟩ : ∃ t : ℝ, t = 1 - c * δ ^ k / 16 := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ t : ℝ, t = 224 / (c * δ ^ k) := ⟨_, rfl⟩
  have hs₃ : τ₃ ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one (by rw [hτ₃]; linarith)
    (by rw [hτ₃]; linarith) (by norm_num)
  have hs₃0 : 0 ≤ τ₃ ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by rw [hτ₃]; linarith) _
  have hpre₃ : 0 < 1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃ := by
    rw [hK₃, div_div_eq_mul_div]
    have h1 : 7 * τ₃ ^ (1 / 4 : ℝ) * (c * δ ^ k) ≤ 7 * (c * δ ^ k) := by
      have := mul_le_mul_of_nonneg_right hs₃ hε0.le
      linarith
    rw [hτ₃] at h1 ⊢
    linarith
  have hK₃1 : 1 ≤ K₃ := by
    rw [hK₃, le_div_iff₀ hε0]
    linarith
  have hR3ev := h62 τ₃ K₃ (by rw [hτ₃]; linarith) (by rw [hτ₃]; linarith) hK₃1 hpre₃
  have hv₃0 : 0 < (1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃) ^ 2 /
      (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4) := div_pos (pow_pos hpre₃ 2) (by positivity)
  have hαev := h65 δ ⟨hδ0, by linarith⟩
  -- limits as `σ → 0`
  have hf : Tendsto (fun σ : ℝ => (3 * σ) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun σ : ℝ => (3 * σ) ^ (1 / 4 : ℝ)) 0 :=
      (continuousAt_const.mul continuousAt_id).rpow_const (Or.inr (by norm_num))
    have := hc.tendsto
    simp only [mul_zero] at this
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun σ : ℝ => σ) (𝓝[>] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun σ : ℝ => 1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) (𝓝[>] 0) (𝓝 1) := by
    have := tendsto_const_nhds (x := (1 : ℝ)).add
      (((tendsto_const_nhds (x := (3 : ℝ))).mul hf).mul (tendsto_const_nhds (x := (1 : ℝ) ^ 4)))
    convert this using 2
    norm_num
  have hpre2 : Tendsto (fun σ : ℝ => 1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) (𝓝[>] 0)
      (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hid)).sub
      (((tendsto_const_nhds (x := (7 : ℝ))).mul hf).div_const 1)
    convert this using 2
    norm_num
  have hv : Tendsto (fun σ : ℝ => (1 - 3 * σ - 7 * (3 * σ) ^ (1 / 4 : ℝ) / 1) ^ 2 /
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4)) (𝓝[>] 0) (𝓝 1) := by
    have := (hpre2.pow 2).div hB one_ne_zero
    convert this using 2
    norm_num
  have hgap : Tendsto (fun σ : ℝ => (1 + δ) ^ 2 * (1 - 3 * σ) -
      (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + δ / 8)) (𝓝[>] 0)
      (𝓝 ((1 + δ) ^ 2 - (1 + δ / 8))) := by
    have := ((tendsto_const_nhds (x := (1 + δ) ^ 2)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hid))).sub
      ((hB.pow 2).mul (tendsto_const_nhds (x := 1 + δ / 8)))
    convert this using 2
    norm_num
  have hα : Tendsto (fun σ : ℝ => 3 * (3 * σ) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ =>
      mul_pos three_pos (Real.rpow_pos_of_pos (mul_pos three_pos (Set.mem_Ioi.1 hσ)) _)⟩
    have := hf.const_mul 3
    rwa [mul_zero] at this
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 9) (c * δ ^ k / 4) by positivity),
    hv.eventually (lt_mem_nhds (show 1 - v₁ < 1 by linarith)),
    hv.eventually (lt_mem_nhds (show 1 - (1 - τ₃ - 7 * τ₃ ^ (1 / 4 : ℝ) / K₃) ^ 2 /
      (1 + 3 * τ₃ ^ (1 / 4 : ℝ) * K₃ ^ 4) < 1 by linarith)),
    hv.eventually (lt_mem_nhds (show 1 - δ ^ 2 / 5 < 1 by have := pow_pos hδ0 2; linarith)),
    hgap.eventually (lt_mem_nhds (show (0 : ℝ) < (1 + δ) ^ 2 - (1 + δ / 8) by nlinarith)),
    hpre2.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)), hα.eventually hαev]
    with σ hσI hS2 hS3 hS4 hS5 hS7 hS6
  obtain ⟨hσ0, hσlt⟩ := hσI
  have hσ9 : σ ≤ 1 / 9 := hσlt.le.trans (min_le_left _ _)
  have hσε : σ ≤ c * δ ^ k / 4 := hσlt.le.trans (min_le_right _ _)
  have hR2ev := h62 (3 * σ) 1 (by linarith) (by linarith) le_rfl hS7
  rw [prod_atTop_atTop_eq, eventually_atTop_prod_self] at hS6
  obtain ⟨a, ha⟩ := hS6
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (σ / 2) (1 / 2) by positivity)]
    with γ₁ hγ₁I
  obtain ⟨hγ₁0, hγ₁lt⟩ := hγ₁I
  have hγ₁σ : γ₁ ≤ σ / 2 := hγ₁lt.le.trans (min_le_left _ _)
  have h610' := h610 γ₁ ⟨hγ₁0, by linarith [min_le_right (σ / 2) (1 / 2)]⟩
  have hS := hR1ev.and (hR2ev.and (hR3ev.and ((eventually_ge_atTop a).and (h610'.and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 / (γ₁ * γ₂))).and
      (eventually_ge_atTop 1))))))
  filter_upwards [prod_mem_prod hS (Ioo_mem_nhdsGT (show (0 : ℝ) < γ₁ / 2 by positivity))]
    with ⟨r₁, β⟩ hq
  rw [Set.mem_prod] at hq
  obtain ⟨⟨hq1, hq2, hq3, hqa, hq610, hqγ, hq1'⟩, hβ0, hβlt⟩ := hq
  filter_upwards [hq610, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (40 / (β * σ)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (800 / (β ^ 2 * (c * δ ^ k))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (160 / (β * (c * δ ^ k)))]
    with r₀ h610r hr₀1 hr₀a hr₀b hr₀c
  have hT := fun X : ℝ => tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_ge_atTop X
  have hTs := fun Y : ℝ =>
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop Y
  filter_upwards [h610r, eventually_ge_atTop (10 ^ 14), eventually_ge_atTop a,
    hT ((8 / β) / σ), hT ((8 / β) / (γ₂ / 6)), hT ((8 / β) / (1 - γ₂)),
    hT ((8 / β + 20 / β + 1 + 1) / (σ / 4)), hT ((8 / γ₁ + 1 + 1) / (γ₂ / 4)),
    hT (((r₀ : ℝ) + 1) / (β / 4)), hT ((20 / β + 3) / (7 / 16 * (c * δ ^ k))),
    hT ((1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + 8 / δ) * (1 - 3 * σ) /
      ((1 + δ) ^ 2 * (1 - 3 * σ) - (1 + 3 * (3 * σ) ^ (1 / 4 : ℝ) * 1 ^ 4) ^ 2 * (1 + δ / 8))),
    hT (10 / δ), hT ((2 + β / 4) / (β / 4) ^ 2), hT ((2 + β / 5 / 2) / (β / 5 / 2) ^ 2),
    hT ((2 + γ₁ / 2 / 2) / (γ₁ / 2 / 2) ^ 2),
    hTs (2 * (1 + δ) / δ + 1), hTs (4 / β), hTs (r₀ * B₁ / (1 - δ) + 1)]
    with n hn610 hn14 hna t1 t2 t3 t4 t5 t6 t8 t9 t10 tc1 tc2 tc3 sq1 sq2 sq3
  intro V _ _ hcard H hH hsize
  subst hcard
  simp only [Function.comp_apply] at sq1 sq2 sq3
  exact thm61_at hH hsize hc0 hβ0 hγ₁0 hσ0 hσ9 hq1' hr₀1 hβlt.le hγ₁σ hγ₂0 hγ₂1 hδ0 hδ1 hB₁0
    hS2 hS3 hS4 hS5 hε0 hε1 hτ₃ hσε hqγ hr₀a hr₀b hr₀c hn14 hqa t1 t2 t3 t4 t5 t6 t8 t9 t10
    tc1 tc2 tc3 sq1 sq2 sq3 hB₁ hv₁
    (fun H'' hH'' hsz => hq1 V H'' hH'' hsz) (fun H'' hH'' hsz => hq2 V H'' hH'' hsz)
    (fun H'' hH'' hsz => hq3 V H'' hH'' hsz) (hn610 V rfl)
    fun r har hrδ H'' hH'' hsz => ha (Fintype.card V) r hna har V rfl hrδ H'' hH'' hsz

/-- **Theorem 6.1 (colouring large and medium edges).** Assume Theorem 6.4 of Molloy and Reed
in the following weaker form: for every $\zeta \in (0, 1]$ and every sufficiently large integer
$\Delta$, every finite simple graph $G$ with maximum degree at most $\Delta$ in which the
neighbourhood of every vertex spans at most $(1 - \zeta)\binom{\Delta}{2}$ edges has a proper
vertex colouring with $\lfloor (1 - 10^{-9}\zeta^3)\Delta \rfloor$ colours. (The paper's
Theorem 6.4 gives $(1 - \zeta/e^6)\Delta$ colours.)
Assume also Theorem 4.6′ in the following form: for every $\alpha \in (0, 1)$, every integer
$r \ge 2$ and every sufficiently large $n$, if $H$ is a linear hypergraph on $n$ vertices whose
edges have at most $r$ vertices, $D \ge \sqrt n$ is an integer with $d_H(v) \le D$ for every
vertex $v$, $C$ is a finite set of at least $(1 + \alpha) D$ colours, and every edge $e$ has a
set $C(e) \subseteq C$ of at most $\alpha D/2$ forbidden colours, then $H$ has a proper edge
colouring $\varphi$ with colours in $C$ and $\varphi(e) \notin C(e)$ for every edge $e$.

Then Theorem 6.1 holds: for every sufficiently small $\gamma_2 > 0$, then every sufficiently
small $\delta > 0$, then every sufficiently small $\sigma > 0$, then every sufficiently small
$\gamma_1 > 0$, then all pairs $(r_1, \beta)$ with $r_1$ a sufficiently large integer and
$\beta > 0$ sufficiently small, then every sufficiently large integer $r_0$, and then every
sufficiently large $n$ (the paper's hierarchy $0 < 1/n_0 \ll 1/r_0 \ll 1/r_1, \beta \ll \gamma_1
\ll \sigma \ll \delta \ll \gamma_2 \ll 1$), every linear hypergraph $H$ on $n$ vertices all of
whose edges have more than $r_1$ vertices has a Type A colouring or a Type B colouring.

Here a hypergraph is linear if any two distinct edges share at most one vertex, and an edge
colouring is proper if distinct intersecting edges get distinct colours. Let
$H_{\mathrm{huge}} = \{e \in H : |e| \ge \beta n/4\}$,
$H_{\mathrm{med}} = \{e \in H : r_1 < |e| \le r_0\}$ and
$H_{\mathrm{ex}} = \{e \in H : \bigl||e| - \sqrt n\bigr| \le \delta \sqrt n\}$; a colour covers
the vertices of the edges of $H$ that have it, and
$\mathrm{vol}(W) = \sum_{e \in W} \binom{|e|}{2} / \binom{n}{2}$. A Type A colouring is a proper
edge colouring $\varphi$ of $H$ with colours in $\{0, \dots, n - 1\}$ that uses at most
$(1 - \sigma) n$ colours on $H$ such that (i) no other edge of $H$ has the colour of a huge
edge, and for some set $C_{\mathrm{med}}$ of at most $\gamma_1 n$ colours, (ii) every medium
edge has a colour in $C_{\mathrm{med}}$ and every colour in $C_{\mathrm{med}}$ covers at most
$\gamma_1 n$ vertices, and (iii) every colour outside $C_{\mathrm{med}}$ that no huge edge has
covers at most $\beta n$ vertices. A Type B colouring is a proper edge colouring
$\varphi$ of $H$ with colours in $\{0, \dots, n - 1\}$ such that
$\mathrm{vol}(H_{\mathrm{ex}}) \ge 1 - \delta$ (a condition on $H$ alone), (i) the colour of
every huge edge covers at most $\delta n$ vertices, and (ii) and (iii) hold for some set
$C_{\mathrm{med}}$ of at most $\gamma_2 n$ colours.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Theorem 6.1. -/
theorem thm_6_1 (h64 : Thm64ConstStatement (1 / 10 ^ 9) 3) (h46 : Thm46wStatement) :
    Thm61Statement :=
  thm_6_1_of_cor65 (by norm_num) (by norm_num) (cor_6_5_const (by norm_num) (by norm_num) h64) h46

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
