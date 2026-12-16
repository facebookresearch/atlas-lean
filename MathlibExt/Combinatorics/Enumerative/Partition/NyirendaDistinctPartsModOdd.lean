/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import MathlibExt.Analysis.SpecialFunctions.AndrewsJacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.Combinatorics.Enumerative.Partition.SignedDistinctParts

/-!
# Nyirenda's identity for distinct parts modulo an odd number

For `r ≥ 1`, the signed count `∑ (-1) ^ (number of parts)` of partitions of `n` into distinct parts
that are congruent to `0`, `r` or `r + 1` modulo `2r + 1` is `(-1) ^ j` when
`2 n = j ((2 r + 1) j ± 1)` and `0` otherwise. The main result is
`MetaMathlibExt.sum_distincts_mod_two_mul_add_one_neg_one_pow_card`.

The proof compares two descriptions of the same function on the open unit disc.

* The truncated products `∏_{i < N} (1 - ε_i X ^ (i + 1))`, where `ε_i` indicates the allowed
  residues, are integer polynomials. Their coefficients are dominated uniformly in `N`, so
  dominated convergence (`tendsto_tsum_of_dominated_convergence`) identifies the limit of their
  values at a point `q` with the sum of the power series whose coefficients are the signed counts
  (these are the coefficients of `Nat.Partition.genFun` by `Nat.Partition.hasProd_genFun`).
* Grouping the factors into blocks of length `2 r + 1` turns the truncated products into the
  partial products of Andrews' form of the Jacobi triple product with `k = i = r`, whose value is
  given by `MetaMathlibExt.andrews_jacobi_triple_product`.

Two power series that agree on the punctured unit disc have equal coefficients, which is read off
from `UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction`.

## References

* Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal of Integer Sequences
  27 (2024), Article 24.6.5, Theorem 9 (Nyirenda).
-/

open Filter Topology
open scoped Polynomial PowerSeries PowerSeries.WithPiTopology

namespace MetaMathlibExt

open MetaMathlibExt.SignedDistinctParts (eps sum_neg_one_pow_card_of_tendsto prod_three
  neg_one_zpow_eq)

private def POdd (r : ℕ) (a : ℕ) : Prop :=
  a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1

private instance (r : ℕ) : DecidablePred (POdd r) := fun a => by unfold POdd; infer_instance

private lemma pOdd_iff {r : ℕ} (hr : 1 ≤ r) (N x : ℕ) (hx : x < 2 * r + 1) :
    POdd r ((2 * r + 1) * N + x + 1) ↔ x = r - 1 ∨ x = r ∨ x = 2 * r := by
  have hmod : ((2 * r + 1) * N + x + 1) % (2 * r + 1) = (x + 1) % (2 * r + 1) := by
    rw [show (2 * r + 1) * N + x + 1 = (x + 1) + (2 * r + 1) * N by ring,
      Nat.add_mul_mod_self_left]
  unfold POdd
  rw [hmod]
  rcases Nat.lt_or_ge (x + 1) (2 * r + 1) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : x + 1 = 2 * r + 1 := by omega
    rw [this, Nat.mod_self]; omega

private lemma odd_block {r : ℕ} (hr : 1 ≤ r) (N : ℕ) (q : ℂ) :
    ∏ x ∈ Finset.range (2 * r + 1),
      (1 - (eps (POdd r) ((2 * r + 1) * N + x) : ℂ) * q ^ ((2 * r + 1) * N + x + 1))
      = (1 - q ^ ((2 * r + 1) * N + r)) * (1 - q ^ ((2 * r + 1) * N + r + 1)) *
        (1 - q ^ ((2 * r + 1) * (N + 1))) := by
  have h := prod_three (M := 2 * r + 1) (a := r - 1) (b := r) (c := 2 * r)
    (by omega) (by omega) (by omega) (fun x => 1 - q ^ ((2 * r + 1) * N + x + 1))
  rw [Finset.prod_congr rfl (g := fun x => if x = r - 1 ∨ x = r ∨ x = 2 * r then
    1 - q ^ ((2 * r + 1) * N + x + 1) else 1)]
  · rw [h, show (2 * r + 1) * (N + 1) = (2 * r + 1) * N + (2 * r + 1) by ring]
    have e1 : (2 * r + 1) * N + (r - 1) + 1 = (2 * r + 1) * N + r := by omega
    have e3 : (2 * r + 1) * N + 2 * r + 1 = (2 * r + 1) * N + (2 * r + 1) := by omega
    simp only [e1, e3]
  · intro x hx
    have hx' := Finset.mem_range.mp hx
    unfold eps
    by_cases hp : POdd r ((2 * r + 1) * N + x + 1)
    · have := (pOdd_iff hr N x hx').1 hp
      simp [hp, this]
    · have : ¬ (x = r - 1 ∨ x = r ∨ x = 2 * r) := fun h =>
        hp ((pOdd_iff hr N x hx').2 h)
      simp [hp, this]

private lemma prod_odd {r : ℕ} (hr : 1 ≤ r) (q : ℂ) (N : ℕ) :
    ∏ i ∈ Finset.range ((2 * r + 1) * N), (1 - (eps (POdd r) i : ℂ) * q ^ (i + 1)) =
      ∏ n ∈ Finset.range N, ((1 - q ^ ((2 * r + 1) * n + r)) *
        (1 - q ^ ((2 * r + 1) * n + r + 1)) * (1 - q ^ ((2 * r + 1) * (n + 1)))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, show (2 * r + 1) * (N + 1) = (2 * r + 1) * N + (2 * r + 1)
      by ring, Finset.prod_range_add]
    congr 1
    rw [odd_block hr N q]
    ring_nf

private def eO (r : ℕ) (j : ℤ) : ℕ := ((2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (r : ℤ) * j).toNat

private lemma two_mul_eO_aux (r : ℕ) (j : ℤ) :
    2 * ((2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (r : ℤ) * j) = (2 * r + 1) * j * j + j := by
  have hd : (2 : ℤ) ∣ (2 * (r : ℤ) + 1) * j * (j + 1) := by
    obtain ⟨t, ht⟩ := Int.even_mul_succ_self j
    exact ⟨(2 * r + 1) * t, by rw [mul_assoc, ht]; ring⟩
  have := Int.mul_ediv_cancel' hd
  linarith

private lemma eO_nonneg (r : ℕ) (j : ℤ) :
    0 ≤ (2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (r : ℤ) * j := by
  have h := two_mul_eO_aux r j
  have h0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have : 0 ≤ (2 * (r : ℤ) + 1) * j * j + j := by
    rcases le_or_gt 0 j with h1 | h1
    · positivity
    · have h2 : 0 ≤ j * j + j := by nlinarith
      nlinarith [mul_self_nonneg j]
  omega

private lemma cast_eO (r : ℕ) (j : ℤ) :
    ((eO r j : ℕ) : ℤ) = (2 * (r : ℤ) + 1) * j * (j + 1) / 2 - (r : ℤ) * j :=
  Int.toNat_of_nonneg (eO_nonneg r j)

private lemma two_mul_cast_eO (r : ℕ) (j : ℤ) :
    2 * ((eO r j : ℕ) : ℤ) = (2 * r + 1) * j * j + j := by
  rw [cast_eO]; exact two_mul_eO_aux r j

private lemma eO_injective {r : ℕ} (hr : 1 ≤ r) : Function.Injective (eO r) := by
  intro a b h
  have h1 := two_mul_cast_eO r a
  have h2 := two_mul_cast_eO r b
  rw [h] at h1
  have h3 : (a - b) * ((2 * (r : ℤ) + 1) * (a + b) + 1) = 0 := by
    linear_combination h1.symm.trans h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · omega
  · exfalso
    have h0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have h1' : (1 : ℤ) ≤ r := by exact_mod_cast hr
    rcases le_or_gt 0 (a + b) with h5 | h5
    · nlinarith
    · nlinarith

private lemma term_odd {r : ℕ} {q : ℂ} (n : ℤ) :
    (-1 : ℂ) ^ n * q ^ ((2 * (r : ℤ) + 1) * n * (n + 1) / 2 - (r : ℤ) * n) =
      (((-1 : ℤ) ^ n.natAbs : ℤ) : ℂ) * q ^ eO r n := by
  rw [neg_one_zpow_eq, ← cast_eO, zpow_natCast]

private lemma triple_odd {r : ℕ} (n : ℕ) (q : ℂ) :
    (1 - q ^ ((2 * (r : ℤ) + 1) * ((n : ℤ) + 1))) *
        (1 - q ^ ((2 * (r : ℤ) + 1) * (n : ℤ) + (r : ℤ))) *
        (1 - q ^ ((2 * (r : ℤ) + 1) * ((n : ℤ) + 1) - (r : ℤ))) =
      (1 - q ^ ((2 * r + 1) * n + r)) * (1 - q ^ ((2 * r + 1) * n + r + 1)) *
        (1 - q ^ ((2 * r + 1) * (n + 1))) := by
  have e1 : (2 * (r : ℤ) + 1) * ((n : ℤ) + 1) = (((2 * r + 1) * (n + 1) : ℕ) : ℤ) := by
    push_cast; ring
  have e2 : (2 * (r : ℤ) + 1) * (n : ℤ) + (r : ℤ) = (((2 * r + 1) * n + r : ℕ) : ℤ) := by
    push_cast; ring
  have e3 : (2 * (r : ℤ) + 1) * ((n : ℤ) + 1) - (r : ℤ) = (((2 * r + 1) * n + r + 1 : ℕ) : ℤ) := by
    push_cast; ring
  rw [e3, e1, e2, zpow_natCast, zpow_natCast, zpow_natCast]
  ring

private theorem hjtp_odd {r : ℕ} (hr : 1 ≤ r) (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun j : ℤ => (((-1 : ℤ) ^ j.natAbs : ℤ) : ℂ) * q ^ eO r j) ∧
    Tendsto (fun N : ℕ => ∏ i ∈ Finset.range ((2 * r + 1) * N),
        (1 - (eps (POdd r) i : ℂ) * q ^ (i + 1))) atTop
      (𝓝 (∑' j : ℤ, (((-1 : ℤ) ^ j.natAbs : ℤ) : ℂ) * q ^ eO r j)) := by
  have hs := andrews_jacobi_triple_product_summable q r r le_rfl hq
  have hm := andrews_jacobi_triple_product_multipliable q r r hr le_rfl hq
  have heq := andrews_jacobi_triple_product q r r hr le_rfl hq
  have hs' := hs.congr fun j => term_odd (r := r) j
  have heq' := (tsum_congr fun j => (term_odd (r := r) j).symm).trans heq
  refine ⟨hs', ?_⟩
  have h0 := hm.hasProd.tendsto_prod_nat
  rw [← heq'] at h0
  refine h0.congr fun N => ?_
  rw [prod_odd hr q N]
  exact Finset.prod_congr rfl fun n _ => triple_odd n q

private lemma eO_natCast (r j : ℕ) : 2 * eO r (j : ℤ) = j * ((2 * r + 1) * j + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, Nat.cast_ofNat, two_mul_cast_eO]
  push_cast
  ring

private lemma eO_neg_natCast (r j : ℕ) :
    2 * eO r (-(j : ℤ)) = j * ((2 * r + 1) * j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [eO]
  · apply Nat.cast_injective (R := ℤ)
    have h1 : 1 ≤ (2 * r + 1) * j := by nlinarith
    rw [Nat.cast_mul, Nat.cast_ofNat, two_mul_cast_eO]
    push_cast [Nat.cast_sub h1]
    ring

/-- **Nyirenda's identity for distinct parts modulo an odd number.** Let $r \ge 1$ and $n$ be
natural numbers, and let $E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct
parts, each congruent to $0$, $r$ or $r + 1$ modulo $2r + 1$, with an even and an odd number of
parts, respectively. If $2n = j((2r + 1)j + 1)$ or $2n = j((2r + 1)j - 1)$ for some integer
$j \ge 0$, then $E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 9 (Nyirenda)
(`jis-2024-24.6.5-thm-9`). -/
public theorem sum_distincts_mod_two_mul_add_one_neg_one_pow_card (r n : ℕ)
    (hr : 1 ≤ r) :
    (∀ j : ℕ, 2 * n = j * ((2 * r + 1) * j + 1) ∨ 2 * n = j * ((2 * r + 1) * j - 1) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1),
          (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, 2 * n ≠ j * ((2 * r + 1) * j + 1) ∧ 2 * n ≠ j * ((2 * r + 1) * j - 1)) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1),
          (-1 : ℤ) ^ p.parts.card = 0) := by
  have hb := sum_neg_one_pow_card_of_tendsto (POdd r) (2 * r + 1) (by omega) (eO r)
    (eO_injective hr) (fun j => (-1 : ℤ) ^ j.natAbs) (fun q _ hq => hjtp_odd hr q hq) n
  constructor
  · rintro j (hj | hj)
    · have := hb.1 (j : ℤ) (by have := eO_natCast r j; omega)
      convert this using 4 <;> simp [POdd]
    · have := hb.1 (-(j : ℤ)) (by have := eO_neg_natCast r j; omega)
      convert this using 4 <;> simp [POdd]
  · intro hj
    have := hb.2 (fun k hk => by
      obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · have := eO_natCast r j
        exact (hj j).1 (by omega)
      · have := eO_neg_natCast r j
        exact (hj j).2 (by omega))
    convert this using 4
    simp [POdd]

end MetaMathlibExt
