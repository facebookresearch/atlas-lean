/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime-exponent unit weights over a prime field

Suppose `k` is an odd prime, `p` is prime, `p ≡ 1 (mod k)` and `p ≢ 1 (mod k²)`.
A length-`k` sequence in `ZMod p` has a nonempty zero-sum subsequence with weights in the
`k`-th powers of the units. A zero entry settles the claim at once. For nonzero entries, index
the cosets of `k`-th powers by the powers of a nontrivial `k`-th root of unity. Two entries in
the same coset can be weighted to cancel; if all cosets occur, weight each term to its root
of unity, and sum the roots.

## References

* Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
  of ℤₙ*, INTEGERS 24 (2024), Article A38, Theorem 7.5, pp. 14–15.
  https://math.colgate.edu/~integers/y38/y38.pdf
-/

namespace MetaMathlibExt

-- The class of the exponent of a unit is a multiple of `d` modulo `k`. The residual
-- exponent is an integer multiple of `k`, which can be absorbed into a unit power.
private theorem exists_unit_pow_residue {p k d : ℕ} [Fact p.Prime] [Fact k.Prime]
    {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) (hd : ¬ k ∣ d) (x : (ZMod p)ˣ) :
    ∃ (r : Fin k) (u : (ZMod p)ˣ), x = (g ^ d) ^ (r : ℕ) * u ^ k := by
  have hd0 : (d : ZMod k) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d k).mp h)
  obtain ⟨e, he⟩ := mem_powers_iff_mem_zpowers.mpr (hg x)
  change g ^ e = x at he
  let r : ZMod k := (e : ZMod k) / (d : ZMod k)
  have hcast : ((d * r.val : ℕ) : ZMod k) = (e : ZMod k) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm, div_mul_cancel₀ _ hd0]
  have hdiv : (k : ℤ) ∣ (e : ℤ) - ((d * r.val : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (d * r.val : ℕ) e k).mp (by simpa using hcast)
  obtain ⟨t, ht⟩ := hdiv
  refine ⟨⟨r.val, ZMod.val_lt r⟩, g ^ t, ?_⟩
  change x = (g ^ d) ^ r.val * (g ^ t) ^ k
  rw [← he, ← pow_mul, ← zpow_natCast g e, ← zpow_natCast g (d * r.val),
    ← zpow_natCast (g ^ t) k, ← zpow_mul, ← zpow_add, mul_comm t, ← ht, add_sub_cancel]

private theorem exists_power_weighted_zeroSum {p k : ℕ} [Fact p.Prime] [Fact k.Prime]
    (hk : k.Prime) (hodd : Odd k) (hpk : p % k = 1) (hpk2 : p % k ^ 2 ≠ 1)
    (x : Fin k → ZMod p) :
    ∃ I : Finset (Fin k), I.Nonempty ∧ ∃ a : Fin k → ZMod p,
      (∀ i ∈ I, ∃ u : ZMod p, IsUnit u ∧ a i = u ^ k) ∧ ∑ i ∈ I, a i • x i = 0 := by
  classical
  have hp := Fact.out (p := p.Prime)
  by_cases hzero : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hzero
    exact ⟨{i}, ⟨i, by simp⟩, fun _ => 1, fun _ _ => ⟨1, isUnit_one, (one_pow k).symm⟩,
      by simp [hi]⟩
  push Not at hzero
  have hmod (m : ℕ) (hm : 1 < m) : m ∣ p - 1 ↔ p % m = 1 := by
    rw [← Nat.modEq_iff_dvd' hp.one_lt.le]
    simp only [Nat.ModEq, Nat.mod_eq_of_lt hm, eq_comm]
  obtain ⟨d, hd⟩ := (hmod k hk.one_lt).mpr hpk
  have hdk : ¬ k ∣ d := by
    rintro ⟨l, hl⟩
    apply hpk2 ((hmod (k ^ 2) (by nlinarith [hk.two_le])).mp ?_)
    exact ⟨l, by rw [hd, hl, pow_two, mul_assoc]⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => hdk (h ▸ dvd_zero k)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let c : (ZMod p)ˣ := g ^ d
  have hck : c ^ k = 1 := by
    rw [show c = g ^ d from rfl, ← pow_mul, mul_comm d k, ← hd, ← hgord, pow_orderOf_eq_one]
  have hcne : (c : ZMod p) ≠ 1 := by
    intro h
    have hg1 : g ^ d = 1 := Units.ext h
    have hle : k * d ≤ d := by
      rw [← hd, ← hgord]
      exact Nat.le_of_dvd hdpos (orderOf_dvd_of_pow_eq_one hg1)
    have := Nat.mul_lt_mul_of_pos_right hk.one_lt hdpos
    omega
  -- Normalize each term to its coset representative by a k-th power of a unit.
  choose r u hru using fun i => exists_unit_pow_residue hg hdk (Units.mk0 (x i) (hzero i))
  let w (i : Fin k) : ZMod p := ((u i)⁻¹ : (ZMod p)ˣ)
  have hw (i : Fin k) : IsUnit (w i) := (u i)⁻¹ |>.isUnit
  have he (i : Fin k) : w i ^ k * x i = (c : ZMod p) ^ (r i : ℕ) := by
    have h : (u i)⁻¹ ^ k * Units.mk0 (x i) (hzero i) = c ^ (r i : ℕ) := by
      rw [show Units.mk0 (x i) (hzero i) = c ^ (r i : ℕ) * u i ^ k from hru i,
        mul_left_comm, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] using
      congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) h
  by_cases hinj : Function.Injective r
  · let e := Equiv.ofBijective r ⟨hinj, Finite.surjective_of_injective hinj⟩
    refine ⟨Finset.univ, ⟨⟨0, hk.pos⟩, Finset.mem_univ _⟩, fun i => w i ^ k,
      fun i _ => ⟨w i, hw i, rfl⟩, ?_⟩
    simp only [smul_eq_mul, he]
    calc
      ∑ i, (c : ZMod p) ^ (r i : ℕ) = ∑ i : Fin k, (c : ZMod p) ^ (i : ℕ) :=
        Equiv.sum_comp e (fun i => (c : ZMod p) ^ (i : ℕ))
      _ = 0 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hc : (c : ZMod p) ^ k = 1 := by
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
            congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hck
        have h := geom_sum_mul (c : ZMod p) k
        rw [hc, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hcne)
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    let b (t : Fin k) := if t = i then -w t else w t
    refine ⟨{i, j}, ⟨i, by simp⟩, fun t => b t ^ k, fun t _ => ⟨b t, ?_, rfl⟩, ?_⟩
    · by_cases h : t = i
      · change IsUnit (if t = i then -w t else w t)
        rw [ite_eq_left h]
        exact (hw t).neg
      · change IsUnit (if t = i then -w t else w t)
        rw [ite_eq_right h]
        exact hw t
    · rw [Finset.sum_pair hne]
      simp [b, hne.symm, smul_eq_mul, hodd.neg_pow, he, hij]

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence; `D_A(M)` is its least element. -/
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

/-- **Davenport constant of $\mathbb{Z}_p$ with $k$-th power unit weights is at most $k$.** Let
$k$ be an odd prime and $p$ a prime with $p \equiv 1 \pmod{k}$ and $p \not\equiv 1 \pmod{k^2}$.
Let $\mathbb{Z}_p = \mathbb{Z}/p\mathbb{Z}$ and let $U(p)^k$ be the set of $k$-th powers of units
of $\mathbb{Z}_p$. Then every sequence $x_1, \dots, x_k$ of $k$ elements of $\mathbb{Z}_p$ has a
$U(p)^k$-weighted zero-sum subsequence: there are a nonempty set $I \subseteq \{1, \dots, k\}$
and weights $a_i \in U(p)^k$ for $i \in I$ with $\sum_{i \in I} a_i x_i = 0$. In other words,
$D_{U(p)^k}(p) \le k$, where $D_A(p)$ is the least positive $\ell$ such that every sequence of
$\ell$ elements of $\mathbb{Z}_p$ has an $A$-weighted zero-sum subsequence.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 7.5 (`integers-2024-A38-thm-7-5`). -/
public theorem davenport_unit_pow_le {k p : ℕ} (hk : k.Prime) (hk2 : k ≠ 2)
    (hp : p.Prime) (hpk : p % k = 1) (hpk2 : p % k ^ 2 ≠ 1) :
    k ∈ davenportSet (ZMod p) (ZMod p) {x : ZMod p | ∃ u : ZMod p, IsUnit u ∧ x = u ^ k} := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact k.Prime := ⟨hk⟩
  refine ⟨hk.pos, fun x => ?_⟩
  exact exists_power_weighted_zeroSum hk (hk.odd_of_ne_two hk2) hpk hpk2 x

end MetaMathlibExt
