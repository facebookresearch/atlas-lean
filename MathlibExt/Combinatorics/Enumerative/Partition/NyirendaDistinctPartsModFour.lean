/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.Combinatorics.Enumerative.Partition.SignedDistinctParts

/-!
# Nyirenda's identity for distinct parts modulo a multiple of four

For `r ≥ 1`, the signed count `∑ (-1) ^ (number of parts)` of partitions of `n` into distinct parts
that are congruent to `0`, `2r + 1` or `2r - 1` modulo `4r` is `(-1) ^ j` when `n = j (2 r j ± 1)`
and `0` otherwise. The main result is `MetaMathlibExt.sum_distincts_mod_four_mul_neg_one_pow_card`.

The proof compares two descriptions of the same function on the open unit disc.

* The truncated products `∏_{i < N} (1 - ε_i X ^ (i + 1))`, where `ε_i` indicates the allowed
  residues, are integer polynomials. Their coefficients are dominated uniformly in `N`, so
  dominated convergence (`tendsto_tsum_of_dominated_convergence`) identifies the limit of their
  values at a point `q` with the sum of the power series whose coefficients are the signed counts
  (these are the coefficients of `Nat.Partition.genFun` by `Nat.Partition.hasProd_genFun`).
* Grouping the factors into blocks of length `4 r` turns the truncated products into the partial
  products of the Jacobi triple product at `z = -q` and nome `q ^ (2 r)`, whose value is given by
  `MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product`.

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

/-! ### Even case -/

private def PEven (r : ℕ) (a : ℕ) : Prop :=
  a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r + 1 ∨ a % (4 * r) = 2 * r - 1

private instance (r : ℕ) : DecidablePred (PEven r) := fun a => by unfold PEven; infer_instance

private lemma pEven_iff {r : ℕ} (hr : 1 ≤ r) (N x : ℕ) (hx : x < 4 * r) :
    PEven r (4 * r * N + x + 1) ↔ x = 2 * r - 2 ∨ x = 2 * r ∨ x = 4 * r - 1 := by
  have hmod : (4 * r * N + x + 1) % (4 * r) = (x + 1) % (4 * r) := by
    rw [show 4 * r * N + x + 1 = (x + 1) + (4 * r) * N by ring, Nat.add_mul_mod_self_left]
  unfold PEven
  rw [hmod]
  rcases Nat.lt_or_ge (x + 1) (4 * r) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : x + 1 = 4 * r := by omega
    rw [this, Nat.mod_self]; omega

private lemma even_block {r : ℕ} (hr : 1 ≤ r) (N : ℕ) (q : ℂ) :
    ∏ x ∈ Finset.range (4 * r), (1 - (eps (PEven r) (4 * r * N + x) : ℂ) * q ^ (4 * r * N + x + 1))
      = (1 - q ^ (4 * r * N + 2 * r - 1)) * (1 - q ^ (4 * r * N + 2 * r + 1)) *
        (1 - q ^ (4 * r * (N + 1))) := by
  have h := prod_three (M := 4 * r) (a := 2 * r - 2) (b := 2 * r) (c := 4 * r - 1)
    (by omega) (by omega) (by omega) (fun x => 1 - q ^ (4 * r * N + x + 1))
  rw [Finset.prod_congr rfl (g := fun x => if x = 2 * r - 2 ∨ x = 2 * r ∨ x = 4 * r - 1 then
    1 - q ^ (4 * r * N + x + 1) else 1)]
  · rw [h, show 4 * r * (N + 1) = 4 * r * N + 4 * r by ring]
    have e1 : 4 * r * N + (2 * r - 2) + 1 = 4 * r * N + 2 * r - 1 := by omega
    have e3 : 4 * r * N + (4 * r - 1) + 1 = 4 * r * N + 4 * r := by omega
    simp only [e1, e3]
  · intro x hx
    have hx' := Finset.mem_range.mp hx
    unfold eps
    by_cases hp : PEven r (4 * r * N + x + 1)
    · have := (pEven_iff hr N x hx').1 hp
      simp [hp, this]
    · have : ¬ (x = 2 * r - 2 ∨ x = 2 * r ∨ x = 4 * r - 1) := fun h =>
        hp ((pEven_iff hr N x hx').2 h)
      simp [hp, this]

private lemma prod_even {r : ℕ} (hr : 1 ≤ r) (q : ℂ) (N : ℕ) :
    ∏ i ∈ Finset.range (4 * r * N), (1 - (eps (PEven r) i : ℂ) * q ^ (i + 1)) =
      ∏ n ∈ Finset.range N, ((1 - q ^ (4 * r * n + 2 * r - 1)) * (1 - q ^ (4 * r * n + 2 * r + 1)) *
        (1 - q ^ (4 * r * (n + 1)))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih, show 4 * r * (N + 1) = 4 * r * N + 4 * r by ring,
      Finset.prod_range_add]
    congr 1
    rw [even_block hr N q]
    ring_nf

private def eE (r : ℕ) (j : ℤ) : ℕ := (2 * r * j * j + j).toNat

private lemma eE_nonneg {r : ℕ} (hr : 1 ≤ r) (j : ℤ) : 0 ≤ 2 * (r : ℤ) * j * j + j := by
  rcases le_or_gt 0 j with h | h
  · positivity
  · have h1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have h2 : 0 ≤ j * j + j := by nlinarith
    have h3 : (r : ℤ) * (j * j) ≥ 1 * (j * j) := mul_le_mul_of_nonneg_right h1 (mul_self_nonneg j)
    nlinarith

private lemma cast_eE {r : ℕ} (hr : 1 ≤ r) (j : ℤ) : ((eE r j : ℕ) : ℤ) = 2 * r * j * j + j :=
  Int.toNat_of_nonneg (eE_nonneg hr j)

private lemma eE_injective {r : ℕ} (hr : 1 ≤ r) : Function.Injective (eE r) := by
  intro a b h
  have := congrArg (Nat.cast : ℕ → ℤ) h
  rw [cast_eE hr, cast_eE hr] at this
  have h2 : (a - b) * (2 * r * (a + b) + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · omega
  · exfalso
    have : 2 * ((r : ℤ) * (a + b)) + 1 = 0 := by linarith
    omega

private lemma term_even {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq0 : q ≠ 0) (n : ℤ) :
    (-q) ^ n * (q ^ (2 * r)) ^ (n * n).toNat =
      (((-1 : ℤ) ^ n.natAbs : ℤ) : ℂ) * q ^ eE r n := by
  have hnn : (((n * n).toNat : ℕ) : ℤ) = n * n := Int.toNat_of_nonneg (mul_self_nonneg n)
  have h1 : (q ^ (2 * r)) ^ (n * n).toNat = q ^ (2 * (r : ℤ) * n * n) := by
    rw [← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    rw [hnn]
    ring
  have h2 : q ^ eE r n = q ^ (2 * (r : ℤ) * n * n + n) := by
    rw [← cast_eE hr n, zpow_natCast]
  rw [h1, h2, zpow_add₀ hq0, ← neg_one_zpow_eq, neg_eq_neg_one_mul, mul_zpow]
  ring

private lemma triple_even {r : ℕ} (hr : 1 ≤ r) {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    (1 - (q ^ (2 * r)) ^ (2 * n + 2)) * (1 + (-q) * (q ^ (2 * r)) ^ (2 * n + 1)) *
        (1 + (-q)⁻¹ * (q ^ (2 * r)) ^ (2 * n + 1)) =
      (1 - q ^ (4 * r * n + 2 * r - 1)) * (1 - q ^ (4 * r * n + 2 * r + 1)) *
        (1 - q ^ (4 * r * (n + 1))) := by
  have h1 : (q ^ (2 * r)) ^ (2 * n + 2) = q ^ (4 * r * (n + 1)) := by
    rw [← pow_mul]; congr 1; ring
  have h2 : (q ^ (2 * r)) ^ (2 * n + 1) = q ^ (4 * r * n + 2 * r - 1) * q := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    have : 1 ≤ 4 * r * n + 2 * r := by omega
    have e : 2 * r * (2 * n + 1) = 4 * r * n + 2 * r := by ring
    omega
  have h3 : q ^ (4 * r * n + 2 * r + 1) = q ^ (4 * r * n + 2 * r - 1) * q * q := by
    rw [← pow_succ, ← pow_succ]
    congr 1
    have : 1 ≤ 4 * r * n + 2 * r := by omega
    omega
  rw [h1, h3, h2]
  field_simp
  ring

private theorem hjtp_even {r : ℕ} (hr : 1 ≤ r) (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun j : ℤ => (((-1 : ℤ) ^ j.natAbs : ℤ) : ℂ) * q ^ eE r j) ∧
    Tendsto (fun N : ℕ => ∏ i ∈ Finset.range (4 * r * N),
        (1 - (eps (PEven r) i : ℂ) * q ^ (i + 1))) atTop
      (𝓝 (∑' j : ℤ, (((-1 : ℤ) ^ j.natAbs : ℤ) : ℂ) * q ^ eE r j)) := by
  have hqb : ‖q ^ (2 * r)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  obtain ⟨hs, hm, heq⟩ :=
    MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct.jacobi_triple_product
      (-q) (q ^ (2 * r)) (neg_ne_zero.2 hq0) hqb
  have hs' := hs.congr fun j => term_even hr hq0 j
  have heq' := (tsum_congr fun j => (term_even hr hq0 j).symm).trans heq
  refine ⟨hs', ?_⟩
  have h0 := hm.hasProd.tendsto_prod_nat
  rw [← heq'] at h0
  refine h0.congr fun N => ?_
  rw [prod_even hr q N]
  exact (Finset.prod_congr rfl fun n _ => triple_even hr hq0 n)

private lemma eE_natCast {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : eE r (j : ℤ) = j * (2 * r * j + 1) := by
  apply Nat.cast_injective (R := ℤ)
  rw [cast_eE hr]
  push_cast
  ring

private lemma eE_neg_natCast {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    eE r (-(j : ℤ)) = j * (2 * r * j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [eE]
  · apply Nat.cast_injective (R := ℤ)
    rw [cast_eE hr]
    have h1 : 1 ≤ 2 * r * j := by nlinarith
    push_cast [Nat.cast_sub h1]
    ring

/-- **Nyirenda's identity for distinct parts modulo a multiple of four.** Let $r \ge 1$ and $n$
be natural numbers, and let $E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct
parts, each congruent to $0$, $2r + 1$ or $2r - 1$ modulo $4r$, with an even and an odd number
of parts, respectively. If $n = j(2rj + 1)$ or $n = j(2rj - 1)$ for some integer $j \ge 0$, then
$E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 9 (Nyirenda)
(`jis-2024-24.6.5-thm-9`). -/
public theorem sum_distincts_mod_four_mul_neg_one_pow_card (r n : ℕ) (hr : 1 ≤ r) :
    (∀ j : ℕ, n = j * (2 * r * j + 1) ∨ n = j * (2 * r * j - 1) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r + 1 ∨ a % (4 * r) = 2 * r - 1),
          (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, n ≠ j * (2 * r * j + 1) ∧ n ≠ j * (2 * r * j - 1)) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (4 * r) = 0 ∨ a % (4 * r) = 2 * r + 1 ∨ a % (4 * r) = 2 * r - 1),
          (-1 : ℤ) ^ p.parts.card = 0) := by
  have hb := sum_neg_one_pow_card_of_tendsto (PEven r) (4 * r) (by omega) (eE r) (eE_injective hr)
    (fun j => (-1 : ℤ) ^ j.natAbs) (fun q hq0 hq => hjtp_even hr q hq0 hq) n
  constructor
  · rintro j (hj | hj)
    · have := hb.1 (j : ℤ) (by rw [eE_natCast hr, hj])
      convert this using 4 <;> simp [PEven]
    · have := hb.1 (-(j : ℤ)) (by rw [eE_neg_natCast hr, hj])
      convert this using 4 <;> simp [PEven]
  · intro hj
    have := hb.2 (fun k hk => by
      obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · rw [eE_natCast hr] at hk
        exact (hj j).1 hk.symm
      · rw [eE_neg_natCast hr] at hk
        exact (hj j).2 hk.symm)
    convert this using 4
    simp [PEven]

end MetaMathlibExt
