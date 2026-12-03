/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Topology.Instances.ZMod
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import MathlibExt.Combinatorics.Enumerative.Partition.LevelFiveEulerDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct

/-!
# Parity of Frobenius partitions with four repetitions

For natural numbers `n`, the number of generalized Frobenius partitions of `4n + 3` with at
most four repetitions of any integer in each row is even. The number of generalized Frobenius
partitions of `4n + 1` with the same repetition bound is odd exactly when `n` is five times
a generalized pentagonal number.

## References

* Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4 Repetitions*,
  INTEGERS 25 (2025), Article A17, pp. 1–17, Theorems 2 and 4 and Lemma 4 (Eq. (15)).
* M. S. Mahadeva Naika, B. Hemanthkumar, and H. S. Sumanth Bharadwaj, *Color Partition
  Identities Arising from Ramanujan’s Theta-Functions*, Acta Math. Vietnam. 41 (2016), pp. 633–660,
  the source of the dissection in Lemma 4.
* Leonhard Euler, *Evolutio producti infiniti $(1-x)(1-x^2)(1-x^3)(1-x^4)(1-x^5)(1-x^6)$
  etc. in seriem simplicem*, Acta Academiae Scientiarum Imperialis Petropolitanae,
  vol. 1780, part I (1783), pp. 47–55 (the pentagonal number theorem).
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

private abbrev Pair (k N : ℕ) :=
  (Fin (N + 1) → Fin (k + 1)) × (Fin (N + 1) → Fin (k + 1))

private def frobSet (k N : ℕ) : Finset (Pair k N) :=
  Finset.univ.filter fun p =>
    ∑ i : Fin (N + 1), (p.1 i : ℕ) = ∑ i : Fin (N + 1), (p.2 i : ℕ) ∧
      ∑ i : Fin (N + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (N + 1), (p.2 i : ℕ) * (i : ℕ) = N

private lemma swap_mem {k N : ℕ} {p : Pair k N} (hp : p ∈ frobSet k N) :
    p.swap ∈ frobSet k N := by
  simp only [frobSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨h1, h2⟩ := hp
  refine ⟨h1.symm, ?_⟩
  simp only [Prod.fst_swap, Prod.snd_swap, mul_add, mul_one, Finset.sum_add_distrib] at h2 ⊢
  omega

private lemma even_card_of_swap {α : Type*} (σ : α → α)
    (T : Finset α) (hmem : ∀ x ∈ T, σ x ∈ T) (hinv : ∀ x ∈ T, σ (σ x) = x)
    (hfree : ∀ x ∈ T, σ x ≠ x) : Even T.card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  have h := Finset.sum_involution (s := T) (f := fun _ => (1 : ZMod 2))
    (fun x _ => σ x) (fun _ _ => by decide) (fun x hx _ => hfree x hx) hmem hinv
  simpa using h

private lemma diag_weight {k N : ℕ} (m : Fin (N + 1) → Fin (k + 1)) :
    ∑ i : Fin (N + 1), (m i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (N + 1), (m i : ℕ) * (i : ℕ) =
      ∑ i : Fin (N + 1), (m i : ℕ) * (2 * (i : ℕ) + 1) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add]
  congr 1
  omega

private def diagSet (k N : ℕ) : Finset (Fin (N + 1) → Fin (k + 1)) :=
  Finset.univ.filter fun m =>
    ∑ i : Fin (N + 1), (m i : ℕ) * (2 * (i : ℕ) + 1) = N

private lemma card_filter_swap_eq_diag (k N : ℕ) :
    ((frobSet k N).filter (fun p => p.swap = p)).card = (diagSet k N).card := by
  have hset : (frobSet k N).filter (fun p => p.swap = p)
      = (diagSet k N).image (fun m => (m, m)) := by
    ext ⟨a, b⟩
    simp only [frobSet, diagSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, hwt⟩, hba, hab⟩
      refine ⟨b, ?_, hba, rfl⟩
      simpa only [hab, diag_weight] using hwt
    · rintro ⟨m, hWm, hma, hmb⟩
      subst a b
      exact ⟨⟨rfl, by rwa [diag_weight]⟩, rfl, rfl⟩
  rw [hset]
  exact Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

/- Swapping the rows pairs off arrays with unequal rows. A fixed column `(i, i)`
contributes `2i + 1`, so modulo two only the bounded odd-part count remains. -/
private lemma frobeniusPartitionRepCount_mod_two (k n : ℕ) :
    frobeniusPartitionRepCount k n ≡
      (diagSet k n).card [MOD 2] := by
  change (frobSet k n).card % 2 = (diagSet k n).card % 2
  have hsplit := Finset.card_filter_add_card_filter_not (s := frobSet k n)
    (fun p => p.swap = p)
  have hfree : Even (((frobSet k n).filter (fun p => ¬ p.swap = p))).card := by
    apply even_card_of_swap Prod.swap
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨swap_mem hx.1, ?_⟩
      simpa only [Prod.swap_swap, ne_eq, eq_comm] using hx.2
    · intro x _
      exact Prod.swap_swap x
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  rw [card_filter_swap_eq_diag] at hsplit
  obtain ⟨b, hb⟩ := hfree
  omega

private def diagonalCount (n : ℕ) : ℕ :=
  (diagSet 4 n).card

private noncomputable def diagonalSeries : (ZMod 2)⟦X⟧ :=
  PowerSeries.mk fun n => (diagonalCount n : ZMod 2)

private noncomputable def boundedFactor (i : ℕ) : (ZMod 2)⟦X⟧ :=
  ∑ j : Fin 5, X ^ ((j : ℕ) * (2 * i + 1))

private lemma coeff_bounded_product (N : ℕ) :
    (∏ i ∈ Finset.range (N + 1), boundedFactor i).coeff N = (diagonalCount N : ZMod 2) := by
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [boundedFactor]
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum]
  simp only [map_sum, coeff_X_pow]
  simp only [diagonalCount, diagSet, Finset.sum_boole]
  simp only [eq_comm]

private lemma boundedFactor_tail (i : ℕ) :
    boundedFactor i = 1 - (-∑ j : Fin 4, (X : (ZMod 2)⟦X⟧) ^
      (((j : ℕ) + 1) * (2 * i + 1))) := by
  simp [boundedFactor, Fin.sum_univ_succ]
  ring

private lemma boundedFactor_order (i : ℕ) :
    (2 * i + 1 : ℕ∞) ≤ (-∑ j : Fin 4, (X : (ZMod 2)⟦X⟧) ^
      (((j : ℕ) + 1) * (2 * i + 1))).order := by
  apply nat_le_order
  intro d hd
  simp only [map_neg, map_sum]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j _
    rw [coeff_X_pow]
    have h : d ≠ ((j : ℕ) + 1) * (2 * i + 1) := by nlinarith
    simp [h]

open scoped PowerSeries.WithPiTopology in
private lemma hasProd_diagonalSeries : HasProd boundedFactor diagonalSeries := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  intro N
  apply tendsto_atTop_of_eventually_const
  intro s (hs : Finset.range (N + 1) ⊆ s)
  rw [← Finset.prod_sdiff hs]
  rw [Finset.prod_congr rfl (fun i _ => boundedFactor_tail i)]
  rw [mul_comm]
  rw [coeff_mul_prod_one_sub_of_lt_order]
  · simpa only [diagonalSeries, coeff_mk] using coeff_bounded_product N
  · intro i hi
    have hi' := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_range, not_lt] at hi'
    have hlt : (N : ℕ∞) < (2 * i + 1 : ℕ) := by
      exact_mod_cast (show N < 2 * i + 1 by omega)
    exact hlt.trans_le (boundedFactor_order i)

private noncomputable abbrev reduceSeries : ℤ⟦X⟧ →+* (ZMod 2)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod 2))

private noncomputable def eulerModTwo (k : ℕ) : (ZMod 2)⟦X⟧ :=
  reduceSeries (qEulerProduct k)

open scoped PowerSeries.WithPiTopology in
private lemma continuous_reduceSeries : Continuous reduceSeries := by
  apply continuous_pi
  intro d
  exact (continuous_of_discreteTopology : Continuous (Int.castRingHom (ZMod 2))).comp
    (continuous_pi_iff.mp (continuous_id : Continuous (id : ℤ⟦X⟧ → ℤ⟦X⟧)) d)

open scoped PowerSeries.WithPiTopology in
private lemma multipliable_minus (a b : ℕ) (ha : a ≠ 0) :
    Multipliable fun i : ℕ => (1 : (ZMod 2)⟦X⟧) - X ^ (a * i + b) := by
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  apply Filter.eventually_atTop.mpr
  refine ⟨n + 1, fun i hi => ?_⟩
  rw [order_neg, order_X_pow]
  have h : n < a * i + b := by nlinarith [Nat.one_le_iff_ne_zero.mpr ha]
  exact_mod_cast h

open scoped PowerSeries.WithPiTopology in
private lemma hasProd_eulerModTwo (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : (ZMod 2)⟦X⟧) - X ^ (k * (i + 1))) (eulerModTwo k) := by
  have hm : Multipliable fun i : ℕ => (1 : ℤ⟦X⟧) - X ^ (k * (i + 1)) := by
    simp_rw [sub_eq_add_neg]
    apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
    intro n
    apply Filter.eventually_atTop.mpr
    refine ⟨n, fun i hi => ?_⟩
    rw [order_neg, order_X_pow]
    have h : n < k * (i + 1) := by nlinarith [Nat.one_le_iff_ne_zero.mpr hk]
    exact_mod_cast h
  have hp := hm.hasProd.map reduceSeries continuous_reduceSeries
  simpa only [eulerModTwo, qEulerProduct, Function.comp_def, reduceSeries,
    map_sub, map_one, map_pow, PowerSeries.map_X] using hp

open scoped PowerSeries.WithPiTopology in
private noncomputable def oddEulerModTwo (k : ℕ) : (ZMod 2)⟦X⟧ :=
  ∏' i : ℕ, (1 - X ^ (k * (2 * i + 1)))

open scoped PowerSeries.WithPiTopology in
private lemma hasProd_oddEulerModTwo (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun i : ℕ => (1 : (ZMod 2)⟦X⟧) - X ^ (k * (2 * i + 1)))
      (oddEulerModTwo k) := by
  have hp := (multipliable_minus (2 * k) k (Nat.mul_ne_zero (by decide) hk)).hasProd
  have he : (fun i : ℕ => (1 : (ZMod 2)⟦X⟧) - X ^ ((2 * k) * i + k)) =
      (fun i : ℕ => (1 : (ZMod 2)⟦X⟧) - X ^ (k * (2 * i + 1))) := by
    funext i
    congr 2
    ring
  rw [he] at hp
  exact hp

open scoped PowerSeries.WithPiTopology in
private lemma oddEulerModTwo_mul (k : ℕ) (hk : k ≠ 0) :
    oddEulerModTwo k * eulerModTwo (2 * k) = eulerModTwo k := by
  have hp := HasProd.even_mul_odd (f := fun i : ℕ =>
      (1 : (ZMod 2)⟦X⟧) - X ^ (k * (i + 1)))
    ((hasProd_oddEulerModTwo k hk).congr_fun fun i => by simp [Nat.mul_add])
    ((hasProd_eulerModTwo (2 * k) (Nat.mul_ne_zero (by decide) hk)).congr_fun
      fun i => by congr 2; ring)
  exact hp.unique (hasProd_eulerModTwo k hk)

private lemma two_eq_zero : (2 : (ZMod 2)⟦X⟧) = 0 := by
  change C (2 : ZMod 2) = 0
  rw [show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma neg_eq_self_modTwo (f : (ZMod 2)⟦X⟧) : -f = f := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, two_eq_zero, zero_mul]

open scoped PowerSeries.WithPiTopology in
private lemma eulerModTwo_double (k : ℕ) (hk : k ≠ 0) :
    eulerModTwo (2 * k) = eulerModTwo k ^ 2 := by
  have hlocal (i : ℕ) : ((1 : (ZMod 2)⟦X⟧) - X ^ (k * (i + 1))) ^ 2 =
      1 - X ^ ((2 * k) * (i + 1)) := by
    rw [sub_sq, two_eq_zero]
    simp only [zero_mul, sub_zero, one_pow]
    rw [← pow_mul]
    have hexp : k * (i + 1) * 2 = 2 * k * (i + 1) := by ring
    rw [hexp, sub_eq_add_neg, neg_eq_self_modTwo]
  have hp := ((hasProd_eulerModTwo k hk).pow 2).congr_fun
    (g := fun i => (1 : (ZMod 2)⟦X⟧) - X ^ ((2 * k) * (i + 1)))
    (fun i => (hlocal i).symm)
  exact (hp.unique (hasProd_eulerModTwo (2 * k) (Nat.mul_ne_zero (by decide) hk))).symm

private lemma boundedFactor_mul (i : ℕ) :
    boundedFactor i * (1 - X ^ (2 * i + 1)) =
      (1 : (ZMod 2)⟦X⟧) - X ^ (5 * (2 * i + 1)) := by
  simp only [boundedFactor, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    zero_mul, pow_zero]
  simp only [Fin.sum_univ_zero, Nat.reduceAdd, zero_add,
    one_mul, add_zero]
  simp only [mul_comm 2 (2 * i + 1), mul_comm 3 (2 * i + 1),
    mul_comm 4 (2 * i + 1), mul_comm 5 (2 * i + 1), pow_mul]
  ring

open scoped PowerSeries.WithPiTopology in
private lemma diagonalSeries_mul_odd :
    diagonalSeries * oddEulerModTwo 1 = oddEulerModTwo 5 := by
  have hp := hasProd_diagonalSeries.mul (hasProd_oddEulerModTwo 1 (by decide))
  apply hp.unique
  exact (hasProd_oddEulerModTwo 5 (by decide)).congr_fun fun i => by
    simpa only [one_mul] using boundedFactor_mul i

private lemma eulerModTwo_ne (k : ℕ) (hk : k ≠ 0) : eulerModTwo k ≠ 0 := by
  intro h
  have hh := congrArg constantCoeff h
  change (constantCoeff (reduceSeries (qEulerProduct k))) = 0 at hh
  rw [← coeff_zero_eq_constantCoeff, reduceSeries, coeff_map,
    coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (by omega)] at hh
  norm_num at hh

private lemma oddEulerModTwo_inverse (k : ℕ) (hk : k ≠ 0) :
    oddEulerModTwo k * eulerModTwo k = 1 := by
  apply mul_right_cancel₀ (eulerModTwo_ne k hk)
  calc
    oddEulerModTwo k * eulerModTwo k * eulerModTwo k =
        oddEulerModTwo k * eulerModTwo k ^ 2 := by ring
    _ = eulerModTwo k := by rw [← eulerModTwo_double k hk, oddEulerModTwo_mul k hk]
    _ = 1 * eulerModTwo k := (one_mul _).symm

private lemma diagonalSeries_mul_euler :
    diagonalSeries * eulerModTwo 5 = eulerModTwo 1 := by
  calc
    diagonalSeries * eulerModTwo 5 =
        diagonalSeries * (oddEulerModTwo 1 * eulerModTwo 1) * eulerModTwo 5 := by
      rw [oddEulerModTwo_inverse 1 (by decide), mul_one]
    _ = (diagonalSeries * oddEulerModTwo 1) * eulerModTwo 5 * eulerModTwo 1 := by ring
    _ = eulerModTwo 1 := by
      rw [diagonalSeries_mul_odd, oddEulerModTwo_inverse 5 (by decide), one_mul]

private lemma eulerModTwo_level_five :
    eulerModTwo 1 * eulerModTwo 5 =
      eulerModTwo 1 ^ 6 + X * eulerModTwo 5 ^ 6 := by
  have h := congrArg reduceSeries one_div_f1_cube_f5_two_dissection
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat] at h
  have h5 : (5 : (ZMod 2)⟦X⟧) = 1 := by
    change C (5 : ZMod 2) = 1
    rw [show (5 : ZMod 2) = 1 by decide, map_one]
  rw [PowerSeries.map_X, two_eq_zero, h5] at h
  simp only [zero_mul, sub_zero, add_zero, one_mul] at h
  change eulerModTwo 2 ^ 10 * eulerModTwo 8 ^ 2 * eulerModTwo 10 ^ 3 * eulerModTwo 20 =
      eulerModTwo 1 ^ 3 * eulerModTwo 2 ^ 3 * eulerModTwo 4 ^ 4 * eulerModTwo 5 *
        eulerModTwo 8 ^ 2 * eulerModTwo 10 ^ 2 * eulerModTwo 20 +
        X * eulerModTwo 1 ^ 3 * eulerModTwo 2 ^ 2 * eulerModTwo 4 ^ 3 * eulerModTwo 5 *
          eulerModTwo 8 ^ 2 * eulerModTwo 10 ^ 3 * eulerModTwo 20 ^ 2 at h
  have h2 := eulerModTwo_double 1 (by decide)
  have h4 := eulerModTwo_double 2 (by decide)
  have h8 := eulerModTwo_double 4 (by decide)
  have h10 := eulerModTwo_double 5 (by decide)
  have h20 := eulerModTwo_double 10 (by decide)
  norm_num only [Nat.reduceMul] at h2 h4 h8 h10 h20
  rw [h20, h10, h8, h4, h2] at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 35 (eulerModTwo_ne 1 (by decide)))
    (pow_ne_zero 9 (eulerModTwo_ne 5 (by decide))))
  linear_combination h

private lemma diagonalSeries_dissection :
    diagonalSeries = (eulerModTwo 1 ^ 3 * oddEulerModTwo 5) ^ 2 + X * eulerModTwo 5 ^ 4 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 (eulerModTwo_ne 5 (by decide)))
  have hc : (eulerModTwo 1 ^ 3 * oddEulerModTwo 5) ^ 2 * eulerModTwo 5 ^ 2 =
      eulerModTwo 1 ^ 6 := by
    rw [← mul_pow, mul_assoc, oddEulerModTwo_inverse 5 (by decide), mul_one, ← pow_mul]
  calc
    diagonalSeries * eulerModTwo 5 ^ 2 = eulerModTwo 1 * eulerModTwo 5 := by
      rw [pow_two, ← mul_assoc, diagonalSeries_mul_euler]
    _ = eulerModTwo 1 ^ 6 + X * eulerModTwo 5 ^ 6 := eulerModTwo_level_five
    _ = ((eulerModTwo 1 ^ 3 * oddEulerModTwo 5) ^ 2 + X * eulerModTwo 5 ^ 4) *
        eulerModTwo 5 ^ 2 := by rw [add_mul, hc]; ring

private lemma expand_two (f : (ZMod 2)⟦X⟧) : expand 2 (by decide) f = f ^ 2 := by
  simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card f

private lemma coeff_square_odd (f : (ZMod 2)⟦X⟧) (n : ℕ) : (f ^ 2).coeff (2 * n + 1) = 0 := by
  rw [← expand_two f, coeff_expand_of_not_dvd]
  omega

private lemma expand_four (f : (ZMod 2)⟦X⟧) : expand 4 (by decide) f = f ^ 4 := by
  change expand (2 * 2) (by decide) f = f ^ 4
  rw [expand_mul 2 (by decide) 2 (by decide), expand_two, expand_two, ← pow_mul]

private lemma coeff_fourth_two (f : (ZMod 2)⟦X⟧) (n : ℕ) : (f ^ 4).coeff (4 * n + 2) = 0 := by
  rw [← expand_four, coeff_expand_of_not_dvd]
  omega

private lemma even_diag_card (n : ℕ) : Even (diagonalCount (4 * n + 3)) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← coeff_mk (4 * n + 3) (fun N => (diagonalCount N : ZMod 2))]
  change diagonalSeries.coeff (4 * n + 3) = 0
  rw [diagonalSeries_dissection, map_add]
  have hsq := coeff_square_odd (eulerModTwo 1 ^ 3 * oddEulerModTwo 5) (2 * n + 1)
  have hfour := coeff_fourth_two (eulerModTwo 5) n
  have he : 4 * n + 3 = 2 * (2 * n + 1) + 1 := by omega
  rw [he, hsq]
  have hX : (X * eulerModTwo 5 ^ 4).coeff (2 * (2 * n + 1) + 1) =
      (eulerModTwo 5 ^ 4).coeff (4 * n + 2) := by
    simpa only [pow_one, show (4 * n + 2) + 1 = 2 * (2 * n + 1) + 1 by omega]
      using coeff_X_pow_mul (eulerModTwo 5 ^ 4) 1 (4 * n + 2)
  rw [zero_add, hX]
  exact hfour

/-- **$\varphi_4(4n+3)$ is even.** Let $\varphi_4(n)$ be the number of generalized Frobenius
partitions of $n$ in which each integer appears at most $4$ times in each row. For every natural
number $n$, $\varphi_4(4n + 3) \equiv 0 \pmod 2$.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Theorem 2 (`integers-2025-A17-thm-2`). -/
public theorem frobeniusPartitionRepCount_four_four_mul_add_three_mod_two (n : ℕ) :
    frobeniusPartitionRepCount 4 (4 * n + 3) ≡ 0 [MOD 2] := by
  exact (frobeniusPartitionRepCount_mod_two 4 (4 * n + 3)).trans
    (Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp (even_diag_card n)))

private lemma coeff_diagonalSeries_four_mul_add_one (n : ℕ) :
    diagonalSeries.coeff (4 * n + 1) = (eulerModTwo 5).coeff n := by
  have hsq : ((eulerModTwo 1 ^ 3 * oddEulerModTwo 5) ^ 2).coeff (4 * n + 1) = 0 := by
    rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, coeff_square_odd]
  calc
    diagonalSeries.coeff (4 * n + 1) = (X * eulerModTwo 5 ^ 4).coeff (4 * n + 1) := by
      rw [diagonalSeries_dissection, map_add, hsq, zero_add]
    _ = (eulerModTwo 5 ^ 4).coeff (4 * n) := by
      simpa only [pow_one] using coeff_X_pow_mul (eulerModTwo 5 ^ 4) 1 (4 * n)
    _ = (eulerModTwo 5).coeff n := by rw [← expand_four, coeff_expand_mul]

open scoped PowerSeries.WithPiTopology in
private lemma coeff_eulerModTwo_five_eq_one_iff (n : ℕ) :
    (eulerModTwo 5).coeff n = 1 ↔ n ∈ Set.range (fun k : ℤ => 5 * pentagonal k) := by
  have h5 : (5 : ℕ) ≠ 0 := by decide
  have hcont : Continuous (expand 5 h5 : (ZMod 2)⟦X⟧ → (ZMod 2)⟦X⟧) := by
    rw [continuous_iff_continuousAt]
    intro f
    rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    by_cases hd : 5 ∣ d
    · simpa only [coeff_expand, ite_eq_left hd] using
        (WithPiTopology.continuous_coeff (ZMod 2) (d / 5)).tendsto f
    · simp only [coeff_expand, ite_eq_right hd, tendsto_const_nhds]
  have hp := (WithPiTopology.hasProd_one_sub_X_pow (ZMod 2)).map (expand 5 h5) hcont
  have he : eulerModTwo 5 = expand 5 h5 (pentagonalSeries (ZMod 2)) := by
    apply (hasProd_eulerModTwo 5 h5).unique
    exact hp.congr_fun fun i => by simp [Function.comp_apply, pow_mul]
  rw [he]
  by_cases hn : n ∈ Set.range (fun k : ℤ => 5 * pentagonal k)
  · obtain ⟨k, rfl⟩ := hn
    have hsign : (-1 : ZMod 2) = 1 := by decide
    rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow, hsign, one_pow]
    exact ⟨fun _ => ⟨k, rfl⟩, fun _ => rfl⟩
  · have hz : (expand 5 h5 (pentagonalSeries (ZMod 2))).coeff n = 0 := by
      rw [coeff_expand]
      split_ifs with hd
      · apply coeff_pentagonalSeries_eq_zero
        rintro ⟨k, hk⟩
        exact hn ⟨k, by simpa only [hk] using Nat.mul_div_cancel' hd⟩
      · rfl
    simp [hz, hn]

/-- **Parity of $\varphi_4(4n+1)$.** Let $\varphi_4(n)$ be the number of generalized Frobenius
partitions of $n$ in which each integer appears at most $4$ times in each row. For every natural
number $n$, $\varphi_4(4n + 1)$ is odd if and only if $2n = 5k(3k + 1)$ for some integer $k$,
that is, $n = 5k(3k \pm 1)/2$ for some integer $k$.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Theorem 4 (`integers-2025-A17-thm-4`). -/
public theorem frobeniusPartitionRepCount_four_four_mul_add_one_mod_two (n : ℕ) :
    frobeniusPartitionRepCount 4 (4 * n + 1) % 2 = 1 ↔
      ∃ k : ℤ, 2 * (n : ℤ) = 5 * k * (3 * k + 1) := by
  have hpar : frobeniusPartitionRepCount 4 (4 * n + 1) % 2 = diagonalCount (4 * n + 1) % 2 :=
    frobeniusPartitionRepCount_mod_two 4 (4 * n + 1)
  rw [hpar, ← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd,
    ← coeff_mk (4 * n + 1) (fun d => (diagonalCount d : ZMod 2))]
  change diagonalSeries.coeff (4 * n + 1) = 1 ↔ _
  rw [coeff_diagonalSeries_four_mul_add_one, coeff_eulerModTwo_five_eq_one_iff]
  change (∃ k : ℤ, 5 * pentagonal k = n) ↔ _
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    push_cast
    have hk := two_mul_natCast_pentagonal_neg (-k)
    rw [neg_neg] at hk
    linear_combination 5 * hk
  · rintro ⟨k, hk⟩
    refine ⟨-k, Nat.cast_injective (R := ℤ) ?_⟩
    push_cast
    nlinarith only [two_mul_natCast_pentagonal_neg k, hk]

end

end MetaMathlibExt
