/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Data.Nat.Factorial.Basic

/-! # Removing finitely many differences from a large set -/

namespace MetaMathlibExt

-- Color alternating blocks of length m with two colors. On a monochromatic progression,
-- successive block numbers differ by either d / m or d / m + 1. Their parity forces the
-- same increment every time; after m steps their total increase is exactly d.
private lemma block_parity {m a d : ℕ} (hm : 0 < m)
    (mono : ∀ i < m, (a + i * d) / m % 2 = (a + (i + 1) * d) / m % 2) : m ∣ d := by
  let q (i : ℕ) := (a + i * d) / m
  let t := if d / m % 2 = 0 then d / m else d / m + 1
  have step (i : ℕ) (hi : i < m) : q (i + 1) = q i + t := by
    have parity : q i % 2 = q (i + 1) % 2 := mono i hi
    have rules : q (i + 1) = q i + d / m + if m ≤ (a + i * d) % m + d % m then 1 else 0 := by
      dsimp only [q]; rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_div hm]
    dsimp only [t]; split <;> split at rules <;> omega
  have sum (i : ℕ) (hi : i ≤ m) : q i = q 0 + i * t := by
    induction i with
    | zero => simp
    | succ j ih => rw [step j (by omega), ih (by omega), Nat.succ_mul, Nat.add_assoc]
  have last : q m = q 0 + d := by simp [q, Nat.add_mul_div_left _ _ hm]
  exact ⟨t, by have := sum m le_rfl; omega⟩

/-- **Finite removal preserves $r$-largeness.** Let $r \ge 2$. If a set
$D \subseteq \mathbb{N}$ is $r$-large and $F \subseteq \mathbb{N}$ is finite, then $D \setminus F$
is $r$-large.

The source states this for every $r$, but it fails for $r = 1$: $D = F = \{1\}$ is a
counterexample, since $\{1\}$ is $1$-large and $\emptyset$ is not.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 3. -/
public theorem rLarge_sdiff_finite (r : ℕ) (D F : Set ℕ) (hr : 2 ≤ r)
    (hD : IsRLarge r D) (hF : F.Finite) :
    IsRLarge r (D \ F) := by
  obtain ⟨B, bound⟩ := hF.bddAbove
  let m := (B + 1) * B.factorial
  have hm : 0 < m := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
  let blocks (v : ℕ+) : Fin r := ⟨v.val / m % 2, (Nat.mod_lt _ (by decide)).trans_le hr⟩
  obtain ⟨z, hz, a, g, hgD, shape⟩ := hD.2.2 blocks (m + 1) (by omega)
  have div : m ∣ g := by
    apply block_parity (a := a.val) hm
    intro i hi
    let j : Fin (m + 1) := ⟨i, by omega⟩
    let j' : Fin (m + 1) := ⟨i + 1, by omega⟩
    have e := congrArg Fin.val (hz j j')
    change (z j).val / m % 2 = (z j').val / m % 2 at e
    simpa only [shape, j, j'] using e
  have gbig : B < g := calc
    B < B + 1 := Nat.lt_succ_self _
    _ ≤ m := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    _ ≤ g := Nat.le_of_dvd (hD.1 hgD) div
  have fresh : g ∉ F := fun h => gbig.not_ge (bound h)
  refine ⟨fun _ h => hD.1 h.1, hD.2.1, ?_⟩
  intro c k hk
  -- If the long progression has a forbidden gap f, take every (g / f)-th term.
  let K := k * (g + 1) + 1
  obtain ⟨x, hx, b, f, hf, terms⟩ := hD.2.2 c K (Nat.succ_pos _)
  obtain ⟨stride, hs, good⟩ : ∃ stride ≤ g + 1, f * stride ∈ D \ F := by
    by_cases bad : f ∈ F
    · have fact := Nat.dvd_factorial (hD.1 hf) (bound bad)
      obtain ⟨t, ht⟩ := (fact.trans (dvd_mul_left _ (B + 1))).trans div
      refine ⟨t, ?_, ht ▸ ⟨hgD, fresh⟩⟩
      have : t ≤ g := ht ▸ Nat.le_mul_of_pos_left _ (hD.1 hf)
      omega
    · exact ⟨1, by omega, by rw [Nat.mul_one]; exact ⟨hf, bad⟩⟩
  let pick (i : Fin k) : Fin K :=
    ⟨i.val * stride, Nat.lt_succ_of_le (Nat.mul_le_mul i.isLt.le hs)⟩
  refine ⟨x ∘ pick, fun i j => hx (pick i) (pick j), b, f * stride, good, ?_⟩
  intro i
  simp only [Function.comp_apply, terms, pick, Nat.mul_assoc, Nat.mul_comm stride f]

end MetaMathlibExt
