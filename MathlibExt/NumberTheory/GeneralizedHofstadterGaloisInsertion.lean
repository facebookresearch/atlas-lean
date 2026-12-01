/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount
import Mathlib.Data.Nat.Find

/-!
# Galois insertion between iterated Hofstadter functions

For `k ≥ 1` and every natural number `j`, the `j`th iterates of `hofstadterF k` and
`hofL k` form a Galois connection, with `hofstadterF k` iterated `j` times as the left
adjoint. Composing the left adjoint with the right adjoint gives the identity.

For one iterate, we identify `hofL k m` as the predecessor of the first index at which
`hofstadterF k` exceeds `m`. This uses the recurrence for `hofstadterF` and the formula
for `hofL` in terms of its iterates, rather than first proving the general fibre theorem.

## References

* Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized Hofstadter
  Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
  Corollary 3.2 (p. 11) and Proposition 4.2 (p. 12).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Letouzey/letouzey3.pdf
* Pierre Letouzey, *Coq/Rocq proofs about Hofstadter's function G*, `Article1.v`,
  `Cor_3_2` and `Fkj_Lkj`, https://github.com/letouzey/hofstadter_g/blob/main/Article1.v.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Galois insertion between iterated Hofstadter functions.** Let $k \ge 1$ and $j \ge 0$. Let
$F_k$ be the generalized Hofstadter function, let $x_k[0]\,x_k[1] \cdots$ be the fixed point,
beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and every other letter
$i$ to $i + 1$, let $L_k(m)$ be the length of the word $\tau_k(x_k[0] \cdots x_k[m-1])$, and
write $f^j$ for the $j$-fold iterate of a function $f$. Then for all $n, m \ge 0$,
$F_k^j(n) \le m$ if and only if $n \le L_k^j(m)$, so $F_k^j$ and $L_k^j$ form a Galois
connection; and $F_k^j(L_k^j(m)) = m$ for every $m \ge 0$, so it is a Galois insertion.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Corollary 7 (`jis-2026-26.3.3-cor-7`). -/
theorem hofstadterF_hofL_galoisInsertion {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    GaloisConnection (hofstadterF k)^[j] (hofL k)^[j] ∧
      ∀ m, (hofstadterF k)^[j] ((hofL k)^[j] m) = m := by
  have hbasic := hofstadterF_iterate_basic (j := 1) le_rfl hk
  simp only [Function.iterate_one] at hbasic
  obtain ⟨_, _, _, _, _, hstep, hmono, hsurj, _⟩ := hbasic
  have hfibre (m : ℕ) : hofstadterF k (hofL k m) = m ∧
      hofstadterF k (hofL k m + 1) = m + 1 := by
    have hex : ∃ b, m < hofstadterF k b := by
      obtain ⟨b, hb⟩ := hsurj (m + 1)
      exact ⟨b, by rw [hb]; exact Nat.lt_succ_self m⟩
    have hlt := Nat.find_spec hex
    have hpos : Nat.find hex ≠ 0 := by
      intro hzero
      rw [hzero, hofstadterF_zero] at hlt
      omega
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [ha] at hlt
    change m < hofstadterF k (a + 1) at hlt
    have hle : hofstadterF k a ≤ m := le_of_not_gt <|
      Nat.find_min hex (by rw [ha]; exact Nat.lt_succ_self a)
    obtain hflat | hinc := hstep a
    · omega
    have hprev : hofstadterF k a = m := by omega
    have hnext : hofstadterF k (a + 1) = m + 1 := by omega
    have hiter : (hofstadterF k)^[k] a = (hofstadterF k)^[k - 1] m := calc
      _ = (hofstadterF k)^[(k - 1) + 1] a := by rw [Nat.sub_add_cancel hk]
      _ = _ := by rw [Function.iterate_succ_apply, hprev]
    have hrec := hofstadterF_eq k (n := a + 1) (Nat.succ_pos a)
    rw [Nat.add_sub_cancel, hiter, hnext] at hrec
    have hend : hofL k m = a := by
      rw [(hofL_eq_add_hofCount hk m).2]
      omega
    rw [hend]
    exact ⟨hprev, hnext⟩
  have hgc : GaloisConnection (hofstadterF k) (hofL k) := by
    intro n m
    obtain ⟨hm, hnext⟩ := hfibre m
    constructor
    · intro hn
      by_contra! h
      have hle := hmono (show hofL k m + 1 ≤ n from Nat.succ_le_of_lt h)
      rw [hnext] at hle
      omega
    · intro hn
      exact (hmono hn).trans_eq hm
  have hinv : Function.LeftInverse (hofstadterF k) (hofL k) := fun m => (hfibre m).1
  refine ⟨?_, hinv.iterate j⟩
  induction j with
  | zero => exact GaloisConnection.id
  | succ j ih =>
    rw [Function.iterate_succ (hofstadterF k), Function.iterate_succ' (hofL k)]
    exact hgc.compose ih

end

end MetaMathlibExt
