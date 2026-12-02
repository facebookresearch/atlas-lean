/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WeightedZeroSumCosets
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Zero-sum-free pairs for power weights in a prime field -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

private theorem exists_nonpower {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : p % k = 1) : ∃ g : (ZMod p)ˣ, ¬ ∃ u : (ZMod p)ˣ, u ^ k = g := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hcard := ZMod.card_units p
  have hp₂ := hp.two_le
  have hprod : k * (p / k) = p - 1 := by
    have h := Nat.mod_add_div p k
    rw [hpk] at h
    omega
  have hc : 0 < p / k := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hprod
    omega
  have hlt : p / k < p - 1 := by
    have h := Nat.mul_le_mul_right (p / k) hk
    omega
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
    have H := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ)
      (d := p - 1) (by simpa only [hcard] using dvd_refl (p - 1))
    have hn : 0 < (Finset.univ.filter
        (fun g : (ZMod p)ˣ => orderOf g = p - 1)).card := by
      rw [H]
      have hp₁ : 0 < p - 1 := by omega
      exact Nat.totient_pos.mpr hp₁
    obtain ⟨g, hmem⟩ := Finset.card_pos.mp hn
    exact ⟨g, (Finset.mem_filter.mp hmem).2⟩
  have hnotpow : ¬ ∃ u : (ZMod p)ˣ, u ^ k = g := by
    rintro ⟨u, rfl⟩
    have hkill : (u ^ k) ^ (p / k) = 1 := by
      rw [← pow_mul, hprod, ← hcard]
      exact pow_card_eq_one
    have hd : orderOf (u ^ k) ∣ p / k := orderOf_dvd_of_pow_eq_one hkill
    rw [hg] at hd
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hc hd)
  exact ⟨g, hnotpow⟩

/-- **Weighted zero-sum free pairs for $k$-th power weights modulo a prime.** Let $k \ge 2$, let
$p$ be a prime with $p \equiv 1 \pmod k$, and let $U(p)^k = \{u^k : u \in \mathbb{Z}_p^\times\}$.
Then some sequence $x_1, x_2$ in $\mathbb{Z}_p$ has no $U(p)^k$-weighted zero-sum subsequence:
there is no nonempty $I \subseteq \{1, 2\}$ with weights $a_i \in U(p)^k$ for $i \in I$ such that
$\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_{U(p)^k}(p)$, the least positive $k'$ such that every
sequence of length $k'$ in $\mathbb{Z}_p$ has a $U(p)^k$-weighted zero-sum subsequence, is at
least $3$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.8 (`integers-2024-A38-cor-7-8`). -/
public theorem davenport_unit_pow_ge_three {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : p % k = 1) :
    2 ∉ davenportSet (ZMod p) (ZMod p) {x : ZMod p | ∃ u : ZMod p, IsUnit u ∧ x = u ^ k} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hnotpow⟩ := exists_nonpower hk hp hpk
  let A : Subgroup (ZMod p)ˣ :=
    { carrier := {v | ∃ u : (ZMod p)ˣ, u ^ k = v}
      one_mem' := ⟨1, one_pow k⟩
      mul_mem' := by
        rintro a b ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u * v, by simp [mul_pow]⟩
      inv_mem' := by
        rintro a ⟨u, rfl⟩
        exact ⟨u⁻¹, by simp⟩ }
  have hq : (QuotientGroup.mk (1 : (ZMod p)ˣ) : (ZMod p)ˣ ⧸ A) ≠
      QuotientGroup.mk g := by
    intro he
    apply hnotpow
    change g ∈ A
    rw [QuotientGroup.eq] at he
    simpa using he
  let s : ZMod p := -(g : ZMod p)
  have hs : s ≠ 0 := neg_ne_zero.mpr g.ne_zero
  have hu1 : Units.mk0 (1 : ZMod p) one_ne_zero = 1 := by
    apply Units.ext
    rfl
  have hug : Units.mk0 (-s) (neg_ne_zero.mpr hs) = g := by
    apply Units.ext
    exact neg_neg (g : ZMod p)
  have hno := (pair_no_weightedZeroSum_iff A (x := (1 : ZMod p)) (y := s)
    one_ne_zero hs).mpr (by simpa only [hu1, hug] using hq)
  intro h
  obtain ⟨I, hI, a, ha, hsum⟩ := h.2 ![(1 : ZMod p), s]
  refine hno ⟨I, hI, a, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, ⟨u, rfl⟩, haw⟩ := ha i hi
    refine ⟨u ^ k, ?_, ?_⟩
    · exact ⟨u, rfl⟩
    · simpa using haw.symm
  · simpa only [smul_eq_mul] using hsum

end MetaMathlibExt
