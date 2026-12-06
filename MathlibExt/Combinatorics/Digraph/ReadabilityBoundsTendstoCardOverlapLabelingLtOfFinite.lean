/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import MathlibExt.Combinatorics.Digraph.OverlapLabeling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Short overlap labelings over a finite alphabet are rare

For every finite alphabet, the fraction of digraph relations admitting a short injective
overlap labeling tends to zero. Padding labels with an extra symbol bounds the number of
relations by the number of label assignments, giving a geometric upper bound.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

open Filter Topology

private theorem card_short_labelings_le (α : Type) [Finite α] (n R : ℕ) (c : ℝ)
    (hn : 0 < n) (hR : ∀ r : ℕ, (r : ℝ) < c * n → r ≤ R) :
    Nat.card {G : Fin n → Fin n → Prop // ∃ (ℓ : Fin n → List α) (r : ℕ),
      (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
        IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r} ≤
      (Nat.card α + 1) ^ (n * R) := by
  classical
  let := Fintype.ofFinite α
  let S := {G : Fin n → Fin n → Prop // ∃ (ℓ : Fin n → List α) (r : ℕ),
    (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
      IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r}
  choose ℓ r hr hi hG using fun G : S => G.property
  let encode : S → Fin n → Fin R → Option α := fun G u i => (ℓ G u)[i.val]?
  have hinj : Function.Injective encode := by
    intro G H he
    have hℓ : ℓ G = ℓ H := by
      funext u
      apply List.ext_getElem?
      intro i
      by_cases h : i < R
      · exact congrFun (congrFun he u) ⟨i, h⟩
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        · exact le_trans ((hG H).1 u ▸ hR (r H) (hr H)) (by omega)
        · exact le_trans ((hG G).1 u ▸ hR (r G) (hr G)) (by omega)
    have hlen : r G = r H := by
      rw [← (hG G).1 ⟨0, hn⟩, ← (hG H).1 ⟨0, hn⟩, hℓ]
    apply Subtype.ext
    funext u v
    exact propext (((hG G).2 u v).trans (by rw [hℓ, hlen]; exact ((hG H).2 u v).symm))
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm, S] using Nat.card_le_card_of_injective encode hinj

/-- **Short labelings over a fixed alphabet are rare (digraphs).**
For every finite alphabet `α` there is `c > 0` such that the fraction of relations
`G : Fin n → Fin n → Prop` whose digraph `⟨G⟩` has an injective overlap labeling over `α` of
some length `r < c n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (constant-size alphabet; proof in
Section 4.1). -/
public theorem tendsto_card_overlapLabeling_lt_of_finite (α : Type) [Finite α] :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // ∃ (ℓ : Fin n → List α) (r : ℕ),
        (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
          IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r} : ℝ) / 2 ^ (n ^ 2)) atTop (𝓝 0)
    := by
  classical
  let k := Nat.card α + 1
  have hk : 0 < k := by simp [k]
  have hkR : 0 < 2 * (k : ℝ) := by positivity
  let c : ℝ := 1 / (2 * k)
  refine ⟨c, by positivity, ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  filter_upwards [eventually_ge_atTop 2] with n hn
  let R := n / (2 * k)
  have hR : ∀ r : ℕ, (r : ℝ) < c * n → r ≤ R := by
    intro r hr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr
    have hr' : (r : ℝ) < (n : ℝ) / (2 * k) := by
      simpa [c, div_eq_mul_inv, mul_comm] using hr
    have h := (lt_div_iff₀ hkR).mp hr'
    exact_mod_cast h.le
  have hcount := card_short_labelings_le α n R c (by omega) hR
  have hcount' : Nat.card {G : Fin n → Fin n → Prop //
      ∃ (ℓ : Fin n → List α) (r : ℕ), (r : ℝ) < c * n ∧ Function.Injective ℓ ∧
        IsOverlapLabeling (⟨G⟩ : Digraph (Fin n)) ℓ r} ≤ 2 ^ (k * (n * R)) := by
    calc
      _ ≤ k ^ (n * R) := hcount
      _ ≤ (2 ^ k) ^ (n * R) :=
        pow_le_pow_left₀ (Nat.zero_le _) (le_of_lt Nat.lt_two_pow_self) _
      _ = _ := (pow_mul _ _ _).symm
  have hhalf : 2 * (k * R) ≤ n := by
    simpa [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.div_mul_le_self n (2 * k)
  have hgap : k * R + 1 ≤ n := by omega
  have hexp : k * (n * R) + n ≤ n ^ 2 := by
    calc
      k * (n * R) + n = n * (k * R + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n hgap
      _ = n ^ 2 := by ring
  have hcountR := (Nat.cast_le (α := ℝ)).mpr hcount'
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hcountR
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mpr
  have heq : (1 / (2 : ℝ)) ^ n * 2 ^ (n ^ 2) = 2 ^ (n ^ 2) / 2 ^ n := by
    rw [one_div_pow, one_div_mul_eq_div]
  rw [heq]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
  have hp : (2 : ℝ) ^ (k * (n * R) + n) ≤ 2 ^ (n ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  rw [pow_add] at hp
  exact le_trans (mul_le_mul_of_nonneg_right hcountR (by positivity)) hp

end MathlibExt.Combinatorics.Digraph.OverlapReadability
