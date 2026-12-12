/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Combinatorics.Digraph.OverlapLabeling

/-!
# Almost all digraphs have large readability

Recoding the characters that occur in bounded-length labels gives a finite counting bound.
For a positive logarithmic threshold, the normalized count is bounded by a geometric sequence.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

open Filter Topology

private theorem recode (n r : ℕ) (D : Digraph (Fin n)) (hr : r ≤ n)
    (α : Type) (ℓ : Fin n → List α) (hℓ : IsOverlapLabeling D ℓ r) :
    ∃ L : Fin n → List (Fin (n ^ 2 + 1)), IsOverlapLabeling D L r := by
  classical
  let occ : Fin n × Fin n → Option α := fun p => (ℓ p.1)[p.2.val]?
  let A := Set.range occ
  let : Fintype A := Fintype.ofFinite A
  have hcard : Fintype.card A ≤ Fintype.card (Fin (n ^ 2 + 1)) := by
    have h := Fintype.card_range_le occ
    simp only [Fintype.card_prod, Fintype.card_fin] at h ⊢
    exact le_trans h (by nlinarith)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hall : ∀ u, ∀ x ∈ (ℓ u).map some, x ∈ A := by
    intro u x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
    refine ⟨(u, ⟨i, lt_of_lt_of_le (by simpa [hℓ.1 u] using hi) hr⟩), ?_⟩
    simp [occ, hi, he]
  let lift : Fin n → List A := fun u => ((ℓ u).map some).attachWith (fun x => x ∈ A) (hall u)
  have hmap : ∀ u, (lift u).map Subtype.val = (ℓ u).map some := by
    intro u
    simp [lift]
  let L := fun u => (lift u).map e
  refine ⟨L, (fun u => by simp [L, lift, hℓ.1 u]), fun u v => ?_⟩
  rw [hℓ.2 u v, ov_pos_lt_iff, ov_pos_lt_iff]
  have ho : ∀ i, OverlapsBy (L u) (L v) i ↔ OverlapsBy (ℓ u) (ℓ v) i := by
    intro i
    dsimp [L]
    rw [overlapsBy_map_iff e.injective]
    calc
      _ ↔ OverlapsBy ((lift u).map Subtype.val) ((lift v).map Subtype.val) i :=
        (overlapsBy_map_iff Subtype.val_injective).symm
      _ ↔ OverlapsBy ((ℓ u).map some) ((ℓ v).map some) i := by rw [hmap, hmap]
      _ ↔ _ := overlapsBy_map_iff (Option.some_injective α)
  simp only [ho]

private theorem card_readability_le (n R : ℕ) (hn : 0 < n) (hR : R ≤ n) :
    Nat.card {G : Fin n → Fin n → Prop // readability (⟨G⟩ : Digraph (Fin n)) ≤ R} ≤
      (n ^ 2 + 2) ^ (n * R) := by
  classical
  let S := {G : Fin n → Fin n → Prop // readability (⟨G⟩ : Digraph (Fin n)) ≤ R}
  have hex : ∀ G : S, ∃ L : Fin n → List (Fin (n ^ 2 + 1)),
      IsOverlapLabeling (⟨G.val⟩ : Digraph (Fin n)) L
        (readability (⟨G.val⟩ : Digraph (Fin n))) := by
    intro G
    obtain ⟨α, ℓ, _, hℓ⟩ := readability_spec (⟨G.val⟩ : Digraph (Fin n))
    exact recode n _ _ (G.property.trans hR) α ℓ hℓ
  choose L hL using hex
  let encode : S → Fin n → Fin R → Option (Fin (n ^ 2 + 1)) :=
    fun G u i => (L G u)[i.val]?
  have hinj : Function.Injective encode := by
    intro G H he
    have hlabels : L G = L H := by
      funext u
      apply List.ext_getElem?
      intro i
      by_cases hi : i < R
      · exact congrFun (congrFun he u) ⟨i, hi⟩
      · have hG : (L G u).length ≤ i := (hL G).1 u ▸ G.property.trans (by omega)
        have hH : (L H u).length ≤ i := (hL H).1 u ▸ H.property.trans (by omega)
        simp [List.getElem?_eq_none hG, List.getElem?_eq_none hH]
    have hr : readability (⟨G.val⟩ : Digraph (Fin n)) =
        readability (⟨H.val⟩ : Digraph (Fin n)) := by
      rw [← (hL G).1 ⟨0, hn⟩, ← (hL H).1 ⟨0, hn⟩, hlabels]
    apply Subtype.ext
    funext u v
    exact propext (((hL G).2 u v).trans (by rw [hlabels, hr]; exact ((hL H).2 u v).symm))
  simpa [S, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin, ← pow_mul, Nat.mul_comm] using Nat.card_le_card_of_injective encode hinj

/-- **Almost all digraphs have large readability.**
There is `c > 0` such that the fraction of relations `G : Fin n → Fin n → Prop` whose digraph
`⟨G⟩` has `readability ⟨G⟩ < c n / log n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4). -/
public theorem tendsto_card_readability_lt_div_log :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop //
        (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2)) atTop (𝓝 0)
    := by
  classical
  let c : ℝ := Real.log 2 / 12
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hloglim.eventually_ge_atTop c] with n hn hlogc
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let R : ℕ := ⌊c * n / Real.log n⌋₊
  have hR : R ≤ n := Nat.floor_le_of_le ((div_le_iff₀ hlog).mpr (by nlinarith))
  have hRbound : (R : ℝ) * Real.log n ≤ c * n :=
    (le_div_iff₀ hlog).mp (Nat.floor_le (by positivity))
  let S := {G : Fin n → Fin n → Prop //
    (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < c * n / Real.log n}
  let T := {G : Fin n → Fin n → Prop // readability (⟨G⟩ : Digraph (Fin n)) ≤ R}
  let incl : S → T := fun G => ⟨G.val, Nat.le_floor G.property.le⟩
  have hcount : Nat.card S ≤ (n ^ 2 + 2) ^ (n * R) :=
    (Nat.card_le_card_of_injective incl (by
      intro G H he
      exact Subtype.ext (congrArg (fun x : T => x.val) he))).trans
        (card_readability_le n R (by omega) hR)
  have hbase : Real.log ((n : ℝ) ^ 2 + 2) ≤ 3 * Real.log n := by
    have hp : (n : ℝ) ^ 2 + 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) ^ 2 + 2) hp
  have hencoding : (n : ℝ) * R * Real.log ((n : ℝ) ^ 2 + 2) ≤
      Real.log 2 / 4 * (n : ℝ) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * R * (3 * Real.log n) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = 3 * n * ((R : ℝ) * Real.log n) := by ring
      _ ≤ 3 * n * (c * n) := mul_le_mul_of_nonneg_left hRbound (by positivity)
      _ = _ := by dsimp [c]; ring
  have hp : (((n ^ 2 + 2 : ℕ) : ℝ) ^ (n * R)) * 2 ^ n ≤ (2 : ℝ) ^ (n ^ 2) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow]
    push_cast
    have hgap : (n : ℝ) ^ 2 / 4 + n ≤ (n : ℝ) ^ 2 := by nlinarith
    have hgap' := mul_le_mul_of_nonneg_left hgap htwo.le
    nlinarith [hencoding]
  have hcountR : (Nat.card S : ℝ) ≤ ((n ^ 2 + 2 : ℕ) : ℝ) ^ (n * R) := by
    exact_mod_cast hcount
  change (Nat.card S : ℝ) / 2 ^ (n ^ 2) ≤ (1 / 2 : ℝ) ^ n
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mpr
  rw [one_div_pow, one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
  exact (mul_le_mul_of_nonneg_right hcountR (by positivity)).trans hp

end MathlibExt.Combinatorics.Digraph.OverlapReadability
