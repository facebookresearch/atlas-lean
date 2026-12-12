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
# Almost all bipartite graphs have large readability

Labelings can be recoded over an alphabet bounded by their number of character positions.
Counting padded recoded labelings bounds the fraction of graphs with small readability.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

open Filter Topology

private theorem exists_bounded_alphabet (n R : ℕ) (G : Fin n → Fin n → Prop)
    (hr : bipReadability G ≤ R) :
    ∃ (ls lp : Fin n → List (Fin (2 * n * R))),
      IsBipOverlapLabeling G ls lp (bipReadability G) := by
  classical
  obtain ⟨α, ls, lp, hs, hp, hG⟩ := bipReadability_spec G
  let I := (Fin n ⊕ Fin n) × Fin R
  let f : I → Option α := fun i =>
    match i.1 with
    | .inl u => (ls u)[i.2.val]?
    | .inr v => (lp v)[i.2.val]?
  let B := {a : α // ∃ i : I, f i = some a}
  let idx : B → I := fun a => a.property.choose
  have hidx (a : B) : f (idx a) = some a.val := a.property.choose_spec
  have hinj : Function.Injective idx := by
    intro a b h
    apply Subtype.ext
    exact Option.some.inj ((hidx a).symm.trans ((congrArg f h).trans (hidx b)))
  let : Finite B := Finite.of_injective idx hinj
  let : Fintype B := Fintype.ofFinite B
  have hc : Fintype.card B ≤ Fintype.card (Fin (2 * n * R)) := by
    simpa [I, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, two_mul,
      Nat.add_mul] using Fintype.card_le_of_injective idx hinj
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hls (u : Fin n) (a : α) (ha : a ∈ ls u) : ∃ i : I, f i = some a := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨(.inl u, ⟨j, lt_of_lt_of_le (by simpa [hs] using hj) hr⟩),
      by simpa [f] using (List.getElem?_eq_getElem hj).trans (congrArg some he)⟩
  have hlp (v : Fin n) (a : α) (ha : a ∈ lp v) : ∃ i : I, f i = some a := by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨(.inr v, ⟨j, lt_of_lt_of_le (by simpa [hp] using hj) hr⟩),
      by simpa [f] using (List.getElem?_eq_getElem hj).trans (congrArg some he)⟩
  let lsB : Fin n → List B := fun u => (ls u).attachWith _ (hls u)
  let lpB : Fin n → List B := fun v => (lp v).attachWith _ (hlp v)
  have es (u : Fin n) : (lsB u).map Subtype.val = ls u := by simp [lsB]
  have ep (v : Fin n) : (lpB v).map Subtype.val = lp v := by simp [lpB]
  refine ⟨fun u => (lsB u).map e, fun v => (lpB v).map e,
    fun u => by simpa only [List.length_map] using (congrArg List.length (es u)).trans (hs u),
    fun v => by simpa only [List.length_map] using (congrArg List.length (ep v)).trans (hp v),
    fun u v => ?_⟩
  rw [hG, ov_pos_iff, ov_pos_iff]
  simp only [overlapsBy_map_iff e.injective]
  have h : ∀ i, OverlapsBy (lsB u) (lpB v) i ↔ OverlapsBy (ls u) (lp v) i := by
    intro i
    rw [← overlapsBy_map_iff (f := Subtype.val) Subtype.val_injective, es, ep]
  exact (exists_congr h).symm

private theorem card_bounded_bipReadability (n R : ℕ) :
    Nat.card {G : Fin n → Fin n → Prop // bipReadability G ≤ R} ≤
      (2 * n * R + 1) ^ (2 * n * R) := by
  classical
  let S := {G : Fin n → Fin n → Prop // bipReadability G ≤ R}
  choose ls lp hG using fun G : S => exists_bounded_alphabet n R G.val G.property
  let encode : S → (Fin n ⊕ Fin n) → Fin R → Option (Fin (2 * n * R)) := fun G u i =>
    match u with
    | .inl u => (ls G u)[i.val]?
    | .inr v => (lp G v)[i.val]?
  have hinj : Function.Injective encode := by
    intro G H he
    have es : ls G = ls H := by
      funext u
      apply List.ext_getElem?
      intro i
      by_cases hi : i < R
      · exact congrFun (congrFun he (.inl u)) ⟨i, hi⟩
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        · exact le_trans ((hG H).1 u ▸ H.property) (by omega)
        · exact le_trans ((hG G).1 u ▸ G.property) (by omega)
    have ep : lp G = lp H := by
      funext v
      apply List.ext_getElem?
      intro i
      by_cases hi : i < R
      · exact congrFun (congrFun he (.inr v)) ⟨i, hi⟩
      · rw [List.getElem?_eq_none, List.getElem?_eq_none]
        · exact le_trans ((hG H).2.1 v ▸ H.property) (by omega)
        · exact le_trans ((hG G).2.1 v ▸ G.property) (by omega)
    apply Subtype.ext
    funext u v
    exact propext (((hG G).2.2 u v).trans (by rw [es, ep]; exact ((hG H).2.2 u v).symm))
  simpa [S, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin, Fintype.card_sum, ← pow_mul, two_mul, Nat.mul_add,
    Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
    Nat.card_le_card_of_injective encode hinj

/-- **Almost all bipartite graphs have large readability.**
There is `c > 0` such that the fraction of relations `G : Fin n → Fin n → Prop` with
`bipReadability G < c n / log n` tends to `0` as `n → ∞`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 4.1 (proof in Section 4.1 and Appendix A.4). -/
public theorem tendsto_card_bipReadability_lt_div_log :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop // (bipReadability G : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2)) atTop (𝓝 0)
    := by
  classical
  let c : ℝ := Real.log 2 / 24
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hclog : c ≤ Real.log n := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ n)
    dsimp [c]
    linarith
  let R := ⌊c * n / Real.log n⌋₊
  let K := 2 * n * R
  have hR : (R : ℝ) ≤ c * n / Real.log n := Nat.floor_le (by positivity)
  have hRlog : (R : ℝ) * Real.log n ≤ c * n := (le_div_iff₀ hlog).mp hR
  have hRn : R ≤ n := by
    have h := mul_le_mul_of_nonneg_right hclog (Nat.cast_nonneg n)
    have h' : (R : ℝ) ≤ n := by nlinarith
    exact_mod_cast h'
  have hcount : Nat.card {G : Fin n → Fin n → Prop //
      (bipReadability G : ℝ) < c * n / Real.log n} ≤ (K + 1) ^ K := by
    let f : {G : Fin n → Fin n → Prop // (bipReadability G : ℝ) < c * n / Real.log n} →
        {G : Fin n → Fin n → Prop // bipReadability G ≤ R} :=
      fun G => ⟨G.val, Nat.le_floor G.property.le⟩
    exact (Nat.card_le_card_of_injective f (by
      intro G H h
      exact Subtype.ext (congrArg (fun x : {G : Fin n → Fin n → Prop //
        bipReadability G ≤ R} => x.val) h))).trans (card_bounded_bipReadability n R)
  have hKn : K ≤ 2 * n ^ 2 := by
    calc
      K = (2 * n) * R := rfl
      _ ≤ (2 * n) * n := Nat.mul_le_mul_left _ hRn
      _ = 2 * n ^ 2 := by ring
  have hpoly : K + 1 ≤ n ^ 3 := by
    nlinarith [Nat.mul_le_mul_right (n ^ 2) hn]
  have hlogK : Real.log (K + 1) ≤ 3 * Real.log n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < K + 1)
      (by exact_mod_cast hpoly : (K : ℝ) + 1 ≤ (n : ℝ) ^ 3)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hKlog : (K : ℝ) * Real.log n ≤ 2 * c * (n : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hRlog (by positivity : (0 : ℝ) ≤ 2 * n)
    calc
      (K : ℝ) * Real.log n = 2 * n * ((R : ℝ) * Real.log n) := by simp [K]; ring
      _ ≤ 2 * n * (c * n) := h
      _ = 2 * c * (n : ℝ) ^ 2 := by ring
  have hbudget : (K : ℝ) * Real.log (K + 1) + n * Real.log 2 ≤
      (n : ℝ) ^ 2 * Real.log 2 := by
    have h := mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg K)
    have h' : (K : ℝ) * Real.log (K + 1) ≤ 6 * c * (n : ℝ) ^ 2 := by
      nlinarith
    have hgap : (n : ℝ) ^ 2 / 4 + n ≤ (n : ℝ) ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hgap htwo.le
    dsimp [c] at h'
    nlinarith
  have hp : ((K : ℝ) + 1) ^ K * 2 ^ n ≤ 2 ^ (n ^ 2) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow]
    simpa only [Nat.cast_pow] using hbudget
  have hcountR := (Nat.cast_le (α := ℝ)).mpr hcount
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hcountR
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (n ^ 2))).mpr
  rw [one_div_pow, one_div_mul_eq_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mpr
  exact le_trans (mul_le_mul_of_nonneg_right hcountR (by positivity)) hp

end MathlibExt.Combinatorics.Digraph.OverlapReadability
