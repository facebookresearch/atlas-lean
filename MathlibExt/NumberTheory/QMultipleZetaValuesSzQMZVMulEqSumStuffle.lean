/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Stuffle product formula for Schlesinger–Zudilin qMZVs

For SZ-admissible indices `v` and `w` (each empty or with first entry at least `1`), the
product of the Schlesinger–Zudilin qMZVs `ζ_q^{SZ}(v)` and `ζ_q^{SZ}(w)` is the sum of
`ζ_q^{SZ}(u)` over the terms `u` of the stuffle product `v ∗ w`: the quasi-shuffle product
of `v` and `w` as words in the alphabet `ℕ` with the product of letters `a ⋄ b = a + b`,
counted with multiplicity.

The proof adapts the finite-cutoff argument of `bzQMZV_mul_eq_sum_quasiShuffle`: at any
finite cutoff, the product of the partial sums is the sum of the partial sums over the
quasi-shuffle terms, and for admissible indices each coefficient stabilizes once the cutoff
exceeds its degree.

## Main theorems

* `MetaMathlibExt.szQMZV_mul_eq_sum_stuffle`

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  Theorem 2 (`integers-2024-A6-thm-2`).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "W" => (fun (k m : ℕ) => ((X : ℚ⟦X⟧) ^ m * (1 - X ^ m)⁻¹) ^ k)

local notation "shuffleSZ" => (quasiShuffle fun (a b : ℕ) => [a + b])

/-- **Successor cutoff for partial Schlesinger–Zudilin sums.** For a positive cutoff `m`,
raising the cutoff from `m` to `m + 1` adds exactly the summand with largest index `m`:
the weight of the first letter at `m` times the partial sum of the tail at cutoff `m`. -/
private lemma szQMZVPartial_cons_succ {m : ℕ} (hm : 0 < m) (k : ℕ) (ks : List ℕ) :
    szQMZVPartial (k :: ks) (m + 1) =
      szQMZVPartial (k :: ks) m + W k m * szQMZVPartial ks m := by
  simp only [szQMZVPartial_cons, ← Finset.Ico_add_one_left_eq_Ioo, zero_add]
  exact Finset.sum_Ico_succ_top (a := 1) (b := m) hm _

/-- **Successor cutoff for sums of partial Schlesinger–Zudilin sums.** For a formal sum `l`
of tails and a positive cutoff `m`, the sum of the partial sums of `k :: w` at cutoff
`m + 1` is the same sum at cutoff `m` plus the weight of `k` at `m` times the sum of the
partial sums of the tails at cutoff `m`. -/
private lemma sum_partial_succ {m : ℕ} (hm : 0 < m) (k : ℕ) (l : List (List ℕ)) :
    (l.map fun w => szQMZVPartial (k :: w) (m + 1)).sum =
      (l.map fun w => szQMZVPartial (k :: w) m).sum +
        W k m * (l.map fun w => szQMZVPartial w m).sum := by
  simp only [szQMZVPartial_cons_succ hm, List.sum_map_add, List.sum_map_mul_left]

/-- **Product of Schlesinger–Zudilin weights at the same index.** At any index `m`, the
product of the weights of letters `a` and `b` is the weight of the letter `a + b`. -/
private lemma weight_mul {m a b : ℕ} : W a m * W b m = W (a + b) m :=
  (pow_add _ _ _).symm

/-- **Stuffle product at a finite cutoff.** At any finite cutoff, the product of the partial
Schlesinger–Zudilin sums of two indices is the sum of the partial sums over the terms of
their stuffle product. The induction is on the cutoff: raising it by one adds the summands
with the new largest index, which occurs on either side alone or on both sides. -/
private lemma partial_mul (M : ℕ) (u v : List ℕ) :
    szQMZVPartial u (M + 1) * szQMZVPartial v (M + 1) =
      ((shuffleSZ u v).map (szQMZVPartial · (M + 1))).sum := by
  induction M generalizing u v with
  | zero =>
    have hempty : Finset.Ioo 0 1 = ∅ := by decide
    cases u <;> cases v <;> simp [quasiShuffle, szQMZVPartial, hempty, Function.comp_def]
  | succ M ih =>
    rcases u with _ | ⟨a, u⟩
    · simp [quasiShuffle, szQMZVPartial]
    rcases v with _ | ⟨b, v⟩
    · simp [quasiShuffle, szQMZVPartial]
    have hm : 0 < M + 1 := Nat.succ_pos _
    rw [szQMZVPartial_cons_succ hm a u, szQMZVPartial_cons_succ hm b v]
    calc
      _ = szQMZVPartial (a :: u) (M + 1) * szQMZVPartial (b :: v) (M + 1) +
          W a (M + 1) * (szQMZVPartial u (M + 1) * szQMZVPartial (b :: v) (M + 1)) +
          W b (M + 1) * (szQMZVPartial (a :: u) (M + 1) * szQMZVPartial v (M + 1)) +
          W (a + b) (M + 1) * (szQMZVPartial u (M + 1) * szQMZVPartial v (M + 1)) := by
        rw [← weight_mul]
        ring
      _ = _ := by
        rw [ih (a :: u) (b :: v), ih u (b :: v), ih (a :: u) v, ih u v]
        simp only [quasiShuffle.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append, List.sum_append, List.map_map, Function.comp_def,
          sum_partial_succ hm]
        ring

/-- **Stuffle terms of SZ-admissible indices are SZ-admissible.** Every term of the stuffle
product of two indices that are empty or have first entry at least `1` is itself empty or
has first entry at least `1`: its head is a head of one side or a sum of both heads. -/
private lemma head_ge_one_of_mem_shuffleSZ {v w u : List ℕ}
    (hv : ∀ k₁ ∈ v.head?, 1 ≤ k₁) (hw : ∀ k₁ ∈ w.head?, 1 ≤ k₁) (h : u ∈ shuffleSZ v w) :
    ∀ k₁ ∈ u.head?, 1 ≤ k₁ := by
  rcases v with _ | ⟨a, v⟩
  · simpa [quasiShuffle] using (fun h' : u = w => h' ▸ hw) (by simpa [quasiShuffle] using h)
  rcases w with _ | ⟨b, w⟩
  · exact (fun h' : u = a :: v => h' ▸ hv) (by simpa [quasiShuffle] using h)
  have ha : 1 ≤ a := hv a (by simp)
  have hb : 1 ≤ b := hw b (by simp)
  simp only [quasiShuffle.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_map] at h
  rcases h with (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, rfl⟩
  · exact hv
  · exact hw
  · simpa using (show 1 ≤ a + b by omega)

/-- **Schlesinger–Zudilin coefficients at a finite cutoff.** If the first entry of `k`, when
present, is at least `1`, then for `N < M` the coefficient of `q^N` in `ζ_q^{SZ}(k)` equals
the coefficient of `q^N` in the partial sum with all indices below `M`: summands with first
index beyond `N` are divisible by `q^{m}` with `m > N`. -/
private lemma coeff_szQMZV_eq_coeff_partial_of_lt (k : List ℕ)
    (h : ∀ k₁ ∈ k.head?, 1 ≤ k₁) {N M : ℕ} (hNM : N < M) :
    coeff N (szQMZV k) = coeff N (szQMZVPartial k M) := by
  rcases k with _ | ⟨a, u⟩
  · simp [szQMZV, szQMZVPartial]
  have ha : 1 ≤ a := h a (by simp)
  have hstart : coeff N (szQMZV (a :: u)) =
      coeff N (szQMZVPartial (a :: u) (N + 1)) :=
    coeff_szQMZV_eq_coeff_partial _ _
  rw [hstart]
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [szQMZVPartial_cons_succ (m := m) (by omega) a u, map_add, ← ih]
    have hz : coeff N (W a m * szQMZVPartial u m) = 0 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : a ≠ 0)
      rw [show W (a' + 1) m = (X : ℚ⟦X⟧) ^ m *
          (((X ^ m * (1 - X ^ m)⁻¹) ^ a') * (1 - X ^ m)⁻¹) from by
        simp only [pow_succ]
        ring]
      rw [mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega : ¬ m ≤ N)]
    rw [hz, add_zero]

/-- **Stuffle product formula for Schlesinger–Zudilin qMZVs.** Write $\zeta_q^{SZ}$ for the
Schlesinger–Zudilin qMZV. Let $v$ and $w$ be finite lists of natural numbers that are
SZ-admissible, that is, each is empty or has first entry at least $1$. Then
$$\zeta_q^{SZ}(v)\,\zeta_q^{SZ}(w) = \sum_{u} \zeta_q^{SZ}(u),$$
where $u$ runs, counted with multiplicity, over the terms of the stuffle product $v \ast w$: the
quasi-shuffle product of $v$ and $w$ as words in the alphabet $\mathbb{N}$ with the product of
letters $a \diamond b = a + b$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 2 (`integers-2024-A6-thm-2`). -/
public theorem szQMZV_mul_eq_sum_stuffle (v w : List ℕ)
    (hv : ∀ k₁ ∈ v.head?, 1 ≤ k₁) (hw : ∀ k₁ ∈ w.head?, 1 ≤ k₁) :
    szQMZV v * szQMZV w = ((quasiShuffle (fun a b => [a + b]) v w).map szQMZV).sum := by
  ext N
  have hprod : coeff N (szQMZV v * szQMZV w) =
      coeff N (szQMZVPartial v (N + 1) * szQMZVPartial w (N + 1)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hij
    have hij' := Finset.mem_antidiagonal.mp hij
    rw [coeff_szQMZV_eq_coeff_partial_of_lt v hv (by omega : i < N + 1),
      coeff_szQMZV_eq_coeff_partial_of_lt w hw (by omega : j < N + 1)]
  rw [hprod, partial_mul N v w]
  simp only [map_list_sum, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro u hu
  exact (coeff_szQMZV_eq_coeff_partial_of_lt u (head_ge_one_of_mem_shuffleSZ hv hw hu)
    (Nat.lt_succ_self N)).symm

end

end MetaMathlibExt
