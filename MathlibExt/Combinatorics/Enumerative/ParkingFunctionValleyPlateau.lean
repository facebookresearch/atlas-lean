/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunction

/-! # Valley plateaus of uniquely encoded parking functions -/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- Statistic encoding of `f : Fin n → Fin n`: `compare a_i a_{i+1}` for `i ∈ [n-1]`. -/
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

/-- **Valley plateaus of a uniquely encoded parking function equal $1$.** For a map
$g : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$, its statistic encoding is the word of length
$n - 1$ whose $k$-th letter, for $1 \le k \le n - 1$, is $<$, $=$ or $>$ according as
$g(k-1) < g(k)$, $g(k-1) = g(k)$ or $g(k-1) > g(k)$. Let $f$ be a parking function of length $n$
such that every parking function of length $n$ with the same statistic encoding as $f$ equals
$f$, and write $\alpha_k = f(k-1) + 1$ for $1 \le k \le n$. If $2 \le i \le j \le n - 1$,
$\alpha_{i-1} > \alpha_i$, $\alpha_k = \alpha_i$ for every $k$ with $i \le k \le j$, and
$\alpha_j < \alpha_{j+1}$, then $\alpha_k = 1$ for every $k$ with $i \le k \le j$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 51
(`jis-2024-24.8.6-lem-51`). -/
public theorem unique_statEnc_valley_plateau_eq_one (n : ℕ) (f : Fin n → Fin n)
    (hf : IsParkingFunction n f)
    (huniq : ∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f)
    (a b c d : Fin n) (hab : a.val + 1 = b.val) (hbc : b ≤ c) (hcd : c.val + 1 = d.val)
    (hfa : f b < f a) (hconst : ∀ k : Fin n, b ≤ k → k ≤ c → f k = f b) (hfd : f c < f d) :
    ∀ k : Fin n, b ≤ k → k ≤ c → (f k : ℕ) = 0 := by
  let zero : Fin n := ⟨0, Nat.zero_lt_of_lt b.isLt⟩
  let g (k : Fin n) : Fin n := if b.val ≤ k.val ∧ k.val ≤ c.val then zero else f k
  have hdown (k : Fin n) : g k ≤ f k := by
    by_cases hk : b.val ≤ k.val ∧ k.val ≤ c.val
    · rw [show g k = zero from ite_eq_left hk]
      exact Nat.zero_le _
    · rw [show g k = f k from ite_eq_right hk]
  have hg : IsParkingFunction n g := by
    rw [isParkingFunction_iff_card_filter_ge] at hf ⊢
    intro k
    refine (Finset.card_le_card ?_).trans (hf k)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hdown i)
  have hencode : statEnc n g = statEnc n f := by
    funext k
    let i : Fin n := ⟨k.val, by have := k.isLt; omega⟩
    let j : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    change compare (g i).val (g j).val = compare (f i).val (f j).val
    have hij : i.val + 1 = j.val := rfl
    by_cases hi : b.val ≤ i.val ∧ i.val ≤ c.val
    · by_cases hj : b.val ≤ j.val ∧ j.val ≤ c.val
      · rw [show g i = zero from ite_eq_left hi, show g j = zero from ite_eq_left hj,
          hconst i hi.1 hi.2, hconst j hj.1 hj.2]
        rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
      · have hic : i = c := Fin.ext (by omega)
        have hjd : j = d := Fin.ext (by omega)
        rw [hjd] at hj
        rw [hic, hjd]
        have hgcd : g c < g d := by
          rw [show g d = f d from ite_eq_right hj]
          exact lt_of_le_of_lt (hdown c) hfd
        exact (Nat.compare_eq_lt.mpr hgcd).trans (Nat.compare_eq_lt.mpr hfd).symm
    · by_cases hj : b.val ≤ j.val ∧ j.val ≤ c.val
      · have hia : i = a := Fin.ext (by omega)
        have hjb : j = b := Fin.ext (by omega)
        rw [hia] at hi
        rw [hia, hjb]
        have hgba : g b < g a := by
          rw [show g a = f a from ite_eq_right hi]
          exact lt_of_le_of_lt (hdown b) hfa
        exact (Nat.compare_eq_gt.mpr hgba).trans (Nat.compare_eq_gt.mpr hfa).symm
      · rw [show g i = f i from ite_eq_right hi, show g j = f j from ite_eq_right hj]
  have hb : f b = zero :=
    (congrFun (huniq g hg hencode) b).symm.trans (ite_eq_left ⟨le_rfl, hbc⟩)
  intro k hk hkc
  rw [hconst k hk hkc, hb]

end MetaMathlibExt
