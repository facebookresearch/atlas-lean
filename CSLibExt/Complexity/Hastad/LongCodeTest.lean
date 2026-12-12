/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline
import CSLibExt.Complexity.Hastad.LongCode.System
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Håstad's long-code test: completeness and soundness

On a projection game with a large enough left alphabet, Håstad's system of equations
`hastadSys p q G` has an assignment satisfying a `1 - δ` fraction of its equations when the game
is satisfiable, and no assignment satisfying more than a `1/2 + δ` fraction when the game has
small value. Every equation has three distinct variables, all below `numVars G`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 5.4 and Lemmas 5.1-5.3; S. Arora and B. Barak, *Computational Complexity: A
Modern Approach*, Cambridge University Press 2009, §22.5 (Theorem 22.16 and Lemma 22.17).
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
open LongCode BooleanAnalysis.ProjectedTest

private theorem sound_arith {δ δ₀ E W D L Ssat Acc : ℝ} (hδ₀pos : 0 < δ₀) (hδ₀le : δ₀ ≤ δ)
    (hδ₀q : δ₀ ≤ 1 / 4) (hW : 0 < W) (hE : 0 < E) (hDW : D ≤ δ₀ / 2 * W)
    (hlen : E * (W - D) ≤ L) (hcon : (1 / 2 + δ) * L < Ssat) (hup : Ssat ≤ W * Acc) :
    (1 / 2 + δ₀ / 2) * E < Acc := by
  have hD8 : δ₀ * W ≤ 1 / 4 * W := mul_le_mul_of_nonneg_right hδ₀q hW.le
  have b1 : (1 / 2 + δ₀) * (W - D) ≤ (1 / 2 + δ) * (W - D) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have b2 : (1 / 2 + δ₀) * (W * (1 - δ₀ / 2)) ≤ (1 / 2 + δ₀) * (W - D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b4 : 0 ≤ W * (δ₀ * (1 / 4 - δ₀ / 2)) :=
    mul_nonneg hW.le (mul_nonneg hδ₀pos.le (by linarith))
  have a1 : (1 / 2 + δ₀ / 2) * W ≤ (1 / 2 + δ) * (W - D) := by linarith
  have a2 : E * ((1 / 2 + δ₀ / 2) * W) ≤ E * ((1 / 2 + δ) * (W - D)) :=
    mul_le_mul_of_nonneg_left a1 hE.le
  have a3 : (1 / 2 + δ) * (E * (W - D)) ≤ (1 / 2 + δ) * L :=
    mul_le_mul_of_nonneg_left hlen (by linarith)
  have h2 : W * ((1 / 2 + δ₀ / 2) * E) < W * Acc := by nlinarith
  exact lt_of_mul_lt_mul_left h2 hW.le

private theorem compl_arith {δ δ₀ ρ E W D L Ssat : ℝ} (hδ₀pos : 0 < δ₀) (hρδ : ρ ≤ δ₀ / 2)
    (hδ₀le : δ₀ ≤ δ) (hδ₀q : δ₀ ≤ 1 / 4) (hW : 0 < W) (hE : 0 < E) (hDW : D ≤ δ₀ / 2 * W)
    (hlen : E * (W - D) ≤ L) (hsum : L - E * (W * ρ) ≤ Ssat) : (1 - δ) * L ≤ Ssat := by
  have hD8 : δ₀ * W ≤ 1 / 4 * W := mul_le_mul_of_nonneg_right hδ₀q hW.le
  have c1 : W * ρ ≤ W * (δ₀ / 2) := mul_le_mul_of_nonneg_left hρδ hW.le
  have c2 : δ * (W / 2) ≤ δ * (W - D) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have c3 : δ₀ * (W / 2) ≤ δ * (W / 2) := mul_le_mul_of_nonneg_right hδ₀le (by linarith)
  have h1 : W * ρ ≤ δ * (W - D) := by linarith
  have h2 : E * (W * ρ) ≤ E * (δ * (W - D)) := mul_le_mul_of_nonneg_left h1 hE.le
  have h3 : δ * (E * (W - D)) ≤ δ * L := mul_le_mul_of_nonneg_left hlen (by linarith)
  nlinarith

/-- **Gap of Håstad's long-code test.** For every `δ > 0` there are a noise rate `p / q`, a value
bound `η > 0` and an alphabet size `M` such that for every well-formed projection game `G` with at
least one edge, a nonempty right alphabet and left alphabet of size at least `M`, the system
`S = hastadSys p q G` is nonempty, each of its equations has three distinct variables below
`numVars G`, some assignment satisfies at least `(1 - δ) |S|` of its equations if `G` is
satisfiable, and every assignment satisfies at most `(1/2 + δ) |S|` of them if `G` has value at
most `η`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, Theorem 5.4. -/
theorem hastad_test_gap (δ : ℝ) (hδ : 0 < δ) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ, ∀ G : IGame, G.WellFormed →
      0 < G.edges.length → 0 < G.LB → M ≤ G.LA →
      0 < (hastadSys p q G).length ∧
      (∀ c ∈ hastadSys p q G, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 ∧
        c.x1 < numVars G ∧ c.x2 < numVars G ∧ c.x3 < numVars G) ∧
      (G.Satisfiable → ∃ a : List Bool,
        (1 - δ) * ((hastadSys p q G).length : ℝ) ≤ xorSysSatCount (hastadSys p q G) a) ∧
      (G.ValueAtMost η → ∀ a : List Bool,
        (xorSysSatCount (hastadSys p q G) a : ℝ) ≤ (1 / 2 + δ) * (hastadSys p q G).length) := by
  set δ₀ := min δ (1 / 4) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀le : δ₀ ≤ δ := min_le_left _ _
  have hδ₀q : δ₀ ≤ 1 / 4 := min_le_right _ _
  set q : ℕ := ⌈2 / δ₀⌉₊ + 2 with hqdef
  have hq2 : 2 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by positivity
  have hqδ : 2 / δ₀ ≤ q := (Nat.le_ceil _).trans (by rw [hqdef]; push_cast; linarith)
  set ρ : ℝ := ((1 : ℕ) : ℝ) / q with hρdef
  have hρpos : 0 < ρ := by positivity
  have hρδ : ρ ≤ δ₀ / 2 := by
    rw [hρdef, Nat.cast_one, div_le_iff₀ hqpos]
    rw [div_le_iff₀ hδ₀pos] at hqδ; linarith
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  set r : ℝ := ((q - 1 : ℕ) : ℝ) / q with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one hqpos]; exact_mod_cast (by omega : q - 1 < q)
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (show 0 < δ₀ / 4 by positivity) hr1
  refine ⟨1, q, one_pos, by omega, 2 * ρ * δ₀ ^ 2, by positivity, N0 + 1, ?_⟩
  intro G hG hE hm hM
  have hn : 0 < G.LA := by omega
  have hrn : r ^ G.LA ≤ r ^ N0 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  set W : ℝ := (2 : ℝ) ^ G.LB * 2 ^ G.LA * (q : ℝ) ^ G.LA with hWdef
  set D : ℝ := (2 : ℝ) ^ G.LB * 2 ^ G.LA * (2 * ((q - 1 : ℕ) : ℝ) ^ G.LA) with hDdef
  have hWpos : 0 < W := by positivity
  have hDW : D ≤ δ₀ / 2 * W := by
    have : ((q - 1 : ℕ) : ℝ) ^ G.LA = r ^ G.LA * (q : ℝ) ^ G.LA := by
      rw [hrdef, div_pow, div_mul_cancel₀ _ (by positivity)]
    rw [hDdef, hWdef, this]
    have h2 : 2 * r ^ G.LA ≤ δ₀ / 2 := by linarith
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ G.LB * 2 ^ G.LA * (q : ℝ) ^ G.LA := by positivity
    nlinarith
  set E : ℝ := (G.edges.length : ℝ) with hEdef
  have hEpos : (0 : ℝ) < E := by rw [hEdef]; exact_mod_cast hE
  have hpq : 2 * 1 ≤ q := by omega
  have hρ' : ((1 : ℕ) : ℝ) / q = ρ := rfl
  -- edge bounds
  have EB := fun (e : ℕ × ℕ × (Fin G.LA → Fin G.LB)) (a : List Bool) =>
    localTests_bounds 1 q hpq (by omega) hn e.2.2 (tableA G a e.2.1) (tableB G a e.1)
  have hlen := length_eq 1 q G
  have hlenlo : E * (W - D) ≤ ((hastadSys 1 q G).length : ℝ) := by
    rw [hlen]
    have : (G.edges.map fun _ => W - D).sum = E * (W - D) := by
      simp [hEdef]
    rw [← this]
    exact List.sum_le_sum fun e _ => (EB e []).2.1
  have hWD : W / 2 ≤ W - D := by nlinarith
  have hlenpos : 0 < ((hastadSys 1 q G).length : ℝ) := by nlinarith
  refine ⟨by exact_mod_cast hlenpos, sys_wellFormed 1 q G hG, ?_, ?_⟩
  · rintro ⟨σ, τ, hστ⟩
    refine ⟨labelAssign G σ τ, ?_⟩
    rw [satCount_eq]
    have step : ∀ e ∈ G.edges, ((localTests 1 q G.LA G.LB e.2.2).length : ℝ) - W * ρ ≤
        ((((localTests 1 q G.LA G.LB e.2.2).filter fun t =>
          decide ((tableA G (labelAssign G σ τ) e.2.1 t.1 ^^
            tableB G (labelAssign G σ τ) e.1 t.2.1 ^^
            tableB G (labelAssign G σ τ) e.1 t.2.2.1) = t.2.2.2)).length : ℕ) : ℝ) := by
      intro e he
      have h4 := (EB e (labelAssign G σ τ)).2.2.2
      rw [acceptance_labelAssign G hG σ τ e he (hστ e he)] at h4
      have : W * ρ = 2 ^ G.LB * 2 ^ G.LA * (q : ℝ) ^ G.LA * (1 - (1 - ((1 : ℕ) : ℝ) / q)) := by
        rw [hWdef, hρdef]; ring
      rw [this]; exact h4
    have hsum := List.sum_le_sum step
    rw [List.sum_map_sub_const, ← hlen, ← hEdef] at hsum
    exact compl_arith hδ₀pos hρδ hδ₀le hδ₀q hWpos hEpos hDW hlenlo hsum
  · intro hval a
    by_contra hcon
    rw [not_le] at hcon
    rw [satCount_eq] at hcon
    have hup := List.sum_le_sum fun e (_ : e ∈ G.edges) => (EB e a).1
    rw [List.sum_map_mul_left, ← hWdef, ← hρdef] at hup
    have hacc : (1 / 2 + δ₀ / 2) * E < (G.edges.map fun e => acceptance ρ e.2.2
        (foldTable (tableB G a e.1)) (foldTable (tableA G a e.2.1))).sum :=
      sound_arith hδ₀pos hδ₀le hδ₀q hWpos hEpos hDW hlenlo hcon hup
    obtain ⟨σ, τ, hστ⟩ := soundness_core G hG hE hn hm ρ hρpos hρhalf (δ₀ / 2) (by positivity)
      a hacc
    have hv := hval σ τ
    rw [← hEdef] at hστ hv
    have : 0 < ρ * δ₀ ^ 2 * E := by positivity
    linarith

end Cslib.Complexity.Hastad
