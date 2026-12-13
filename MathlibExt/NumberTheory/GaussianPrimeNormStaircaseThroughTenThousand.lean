/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Multiplicities at the norm jumps of Gaussian prime associates -/

namespace MetaMathlibExt
open Finset
private def nn (v : ℕ × ℕ) :=
  v.1 ^ 2 + v.2 ^ 2

private def criterion (v : ℕ × ℕ) :=
  (nn v).Prime ∨ v.2 = 0 ∧ v.1.Prime ∧ v.1 % 4 = 3

private instance decCrit (v) : Decidable (criterion v) := by unfold criterion; infer_instance

private def box (x : ℕ) :=
  Icc 1 x.sqrt ×ˢ range (x.sqrt + 1)

private def sector (x : ℕ) :=
  (box x).filter (fun v ↦ nn v ≤ x ∧ criterion v)

private def sp (x r : ℕ) :=
  (x.primesLE.filter fun p ↦ p % 4 = r).card

private def jump (n : ℕ) : ℕ :=
  (if n = 2 then 1 else 0) + (if n.Prime ∧ n % 4 = 1 then 2 else 0) +
    (if n.sqrt ^ 2 = n ∧ n.sqrt.Prime ∧ n.sqrt % 4 = 3 then 1 else 0)

private theorem splitCount (x r : ℕ) :
    ((range (x + 1)).filter (fun n ↦ n.Prime ∧ n % 4 = r)).card = sp x r := by
  simp only [sp, Nat.primesLE_eq_filter_range, filter_filter]

private theorem inertCount (x : ℕ) :
    ((range (x + 1)).filter (fun n ↦ n.sqrt ^ 2 = n ∧ n.sqrt.Prime ∧ n.sqrt % 4 = 3)).card =
      sp x.sqrt 3 := by
  rw [← splitCount]; symm; refine card_bij' (fun p _ ↦ p ^ 2) (fun n _ ↦ n.sqrt) ?_ ?_ ?_ ?_
  · intro p hp; obtain ⟨b, q, t⟩ := mem_filter.mp hp;
    have a := Nat.le_sqrt'.mp (Nat.le_of_lt_succ (mem_range.mp b)); simp [a, q, t]
  · intro n hn; obtain ⟨b, _e, q, t⟩ := mem_filter.mp hn;
    exact
      mem_filter.mpr
        ⟨mem_range.mpr
            (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (Nat.le_of_lt_succ (mem_range.mp b)))),
          q, t⟩
  · intro p _; exact Nat.sqrt_eq' _
  · intro n hn; exact (mem_filter.mp hn).2.1

private theorem total (x : ℕ) :
    (∑ n ∈ range (x + 1), jump n) = (if 2 ≤ x then 1 else 0) + 2 * sp x 1 + sp x.sqrt 3 := by
  unfold jump; rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ← sum_filter, ← sum_filter];
  simp only [sum_const, nsmul_eq_mul, mul_one, mem_range, Nat.lt_succ_iff, splitCount,
    inertCount, Nat.cast_id];
  ring

private def positions (x : ℕ) :=
  (List.range (x + 1)).filter (fun n ↦ jump n != 0)

private def adj (l : List ℕ) :=
  l.zip l.tail

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 10000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 101, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 101 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 10000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

set_option maxRecDepth 32768
private def fastJump (n : ℕ) : ℕ :=
  (if n = 2 then 1 else 0) + (if testPrime n ∧ n % 4 = 1 then 2 else 0) +
    (if n.sqrt ^ 2 = n ∧ testPrime n.sqrt ∧ n.sqrt % 4 = 3 then 1 else 0)

private theorem fastEq (n : ℕ) : fastJump n = jump n := by simp [fastJump, jump, test_spec]

private def fastS (x : ℕ) :=
  (box x).filter
    (fun v ↦ nn v ≤ x ∧ (testPrime (nn v) ∨ v.2 = 0 ∧ testPrime v.1 ∧ v.1 % 4 = 3))

private theorem fastSEq (x : ℕ) : fastS x = sector x := by
  unfold fastS sector criterion
  simp only [test_spec]

private def bags (x : ℕ) :=
  (List.range (x + 1)).flatMap (fun n ↦ List.replicate (fastJump n) n)

private theorem bagCount (x n : ℕ) : (bags x).count n = if n ≤ x then jump n else 0 := by
  induction x with
  | zero =>
    by_cases h : n = 0; · subst n; decide +kernel
    · simp [bags, show fastJump 0 = 0 by decide +kernel, h]
  | succ x
    ih =>
    rw [bags, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.count_append];
    change (bags x).count n + _ = _; rw [ih, List.count_replicate, fastEq];
    by_cases e : n = x + 1
    · subst n; simp
    · simp [Ne.symm e, show (n ≤ x + 1 ↔ n ≤ x) by omega]

private def coords :=
  ((List.range' 1 100) ×ˢ (List.range 101)).filter fun v ↦
    decide (nn v ≤ 10000 ∧ (testPrime (nn v) ∨ v.2 = 0 ∧ testPrime v.1 ∧ v.1 % 4 = 3))

private theorem coords_eq : (fastS 10000).val = (coords : Multiset (ℕ × ℕ)) := by
  have nd : coords.Nodup :=
    (List.nodup_range' 1 (by decide) |>.product List.nodup_range).filter _
  suffices e : fastS 10000 = ⟨(↑coords : Multiset (ℕ × ℕ)), (Multiset.coe_nodup.mpr nd)⟩ by
    exact congrArg Finset.val e
  ext v; change _ ↔ v ∈ coords; rcases v with ⟨a, b⟩
  simp only [fastS, box, mem_filter, mem_product, mem_Icc, mem_range, coords, List.mem_filter,
    List.mem_product, List.mem_range, List.mem_range', one_mul, decide_eq_true_eq];
  rw [show (10000 : ℕ).sqrt = 100 by decide +kernel]; constructor
  · rintro ⟨⟨⟨ha, hb⟩, hc⟩, r⟩; exact ⟨⟨⟨a - 1, by omega, by omega⟩, hc⟩, r⟩
  · rintro ⟨⟨⟨i, hi, eq⟩, hb⟩, r⟩; exact ⟨⟨⟨by omega, by omega⟩, hb⟩, r⟩

private def allN :=
  coords.map nn

private def into (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: into a bs

private theorem intoPerm (a : ℕ) (l : List ℕ) : (into a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    rw [into]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b l)

private def arrange : List ℕ → List ℕ
  | [] => []
  | a :: l => into a (arrange l)

private theorem arrangePerm (l : List ℕ) : (arrange l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (intoPerm a _).trans (ih.cons a)

private theorem sortedBag : arrange allN = bags 10000 := by decide +kernel

private theorem rawCount (n : ℕ) (hn : n ≤ 10000) : allN.count n = jump n := by
  have h := (arrangePerm allN).count_eq n; rw [sortedBag, bagCount, ite_eq_left hn] at h;
  exact h.symm

private theorem same {x : ℕ} (hx : x ≤ 10000) :
    sector x = (sector 10000).filter (fun v ↦ nn v ≤ x) := by
  ext v; simp only [sector, box, mem_filter, mem_product, mem_range, mem_Icc];
  have a := Nat.sqrt_le_sqrt hx
  have e (h : nn v ≤ x) : v.1 ≤ x.sqrt ∧ v.2 ≤ x.sqrt := by
    unfold nn at h
    exact ⟨Nat.le_sqrt'.mpr (by omega), Nat.le_sqrt'.mpr (by omega)⟩
  constructor
  · rintro ⟨⟨⟨pos, b⟩, c⟩, xv, pr⟩; exact ⟨⟨⟨⟨pos, by omega⟩, by omega⟩, by omega, pr⟩, xv⟩
  · rintro ⟨⟨⟨⟨pos, _⟩, _⟩, _, pr⟩, xv⟩;
    exact ⟨⟨⟨pos, (e xv).1⟩, by have := (e xv).2; omega⟩, xv, pr⟩

private theorem fibres {x n : ℕ} (hx : x ≤ 10000) (hn : n ≤ x) :
    ((sector x).filter (fun v ↦ nn v = n)).card = jump n := by
  have h := rawCount n (hn.trans hx)
  have e : ((sector x).filter fun v ↦ nn v = n) = ((fastS 10000).filter fun v ↦ nn v = n) :=
    by rw [fastSEq, same hx]; ext v; simp only [mem_filter]; constructor <;> grind
  rw [e, ← h, allN, ← Multiset.coe_count, ← Multiset.map_coe, ← coords_eq, Multiset.count_map,
    Finset.card_def, Finset.filter_val];
  congr 2; funext u; exact propext eq_comm

private theorem allCount (x : ℕ) (hx : x ≤ 10000) :
    (sector x).card = (if 2 ≤ x then 1 else 0) + 2 * sp x 1 + sp x.sqrt 3 := by
  rw [← total]
  calc
    _ = ∑ n ∈ range (x + 1), ((sector x).filter fun v ↦ nn v = n).card := by
      symm
      exact
        card_eq_sum_card_fiberwise (f := nn)
            (fun v hv ↦ mem_range.mpr (by have := (mem_filter.mp hv).2.1; omega)) |>.symm
    _ = _ := sum_congr rfl fun n hn ↦ fibres hx (Nat.le_of_lt_succ (mem_range.mp hn))

private def fastP (x r : ℕ) :=
  ((range (x + 1)).filter fun n ↦ testPrime n ∧ n % 4 = r).card

private theorem pEq (x r : ℕ) : fastP x r = sp x r := by
  simp only [fastP, test_spec, splitCount]

private def ends : Fin 4 → ℕ :=
  ![14, 100, 1000, 10000]

private def sv : Fin 4 → ℕ :=
  ![2, 11, 80, 609]

private def iv : Fin 4 → ℕ :=
  ![1, 2, 6, 13]

private def cv : Fin 4 → ℕ :=
  ![6, 25, 167, 1232]

private theorem data (i : Fin 4) :
    sp (ends i) 1 = sv i ∧ sp (ends i).sqrt 3 = iv i ∧ (sector (ends i)).card = cv i := by
  rw [← pEq, ← pEq, ← fastSEq];
  exact
    (by decide +kernel :
        ∀ i : Fin 4,
          fastP (ends i) 1 = sv i ∧
            fastP (ends i).sqrt 3 = iv i ∧ (fastS (ends i)).card = cv i)
      i

private def norms :=
  List.range 10001 |>.filter (fun n ↦ fastJump n != 0)

private theorem checkNorms :
    (norms.filter (fun n ↦ fastJump n == 1)).length = 14 ∧
      (norms.filter (fun n ↦ fastJump n == 2)).length = 609 ∧
        (adj norms).all (fun v ↦ decide (v.2 - v.1 ≤ 68)) = true ∧
          (adj norms).filter (fun v ↦ v.2 - v.1 == 68) = [(9533, 9601)] :=
  by decide +kernel

private theorem positionEq : positions 10000 = norms := by
  unfold positions norms
  apply List.filter_congr; intro n _; rw [fastEq]

private theorem jumpChecks :
    let l := positions 10000
    (l.filter (fun n ↦ jump n == 1)).length = 14 ∧
      (l.filter (fun n ↦ jump n == 2)).length = 609 ∧
        (∀ v ∈ adj l, v.2 - v.1 ≤ 68) ∧
          (adj l).filter (fun v ↦ v.2 - v.1 == 68) = [(9533, 9601)] := by
  intro l; have e : l = norms := positionEq;
  have eq : jump = fastJump := funext fun n ↦ (fastEq n).symm
  rw [e, eq]; obtain ⟨c, d, h, h'⟩ := checkNorms;
  exact ⟨c, d, fun v hv ↦ of_decide_eq_true (List.all_eq_true.mp h v hv), h'⟩

/-- **The Gaussian-prime norm staircase through ten thousand**

Use the sector $a>0,b\ge0$ for representatives up to multiplication by a Gaussian unit.
The input is the prime classification there: $a+bi$ is prime if $a^2+b^2$ is a rational
prime, or if $b=0$ and $a$ is prime with $a\equiv3\pmod4$, and only in those cases.
For $X\le10000$ the count is $[X\ge2]+2\pi_1(X)+\pi_3(\lfloor\sqrt X\rfloor)$, where
$\pi_r$ counts primes congruent to $r\pmod4$. At $14,100,1000,10000$ the split-prime
counts are $2,11,80,609$ and the inert-square counts are $1,2,6,13$, giving sector
totals $6,25,167,1232$. Up to 10000 there are 14 jumps of multiplicity one and 609 of
multiplicity two. The unique largest spacing of adjacent jump norms is $9601-9533=68$;
its interior contains 67 integers. This last count concerns distinct norms, not distances
between Gaussian integers or gaps between ordinary primes.

Source: Barry Mazur and William Stein, [Prime Numbers and the Riemann Hypothesis](https://github.com/williamstein/rh/blob/6f31aafa5bfb3f52ba1ae4b39c4ba409bdc01a34/rh/rh.tex#L4416-L4453),
“Companions to the zeta function”, the sector convention and four Gaussian staircases. -/
public theorem gaussian_prime_norm_staircase_through_ten_thousand :
    let n (v : ℕ × ℕ) := v.1 ^ 2 + v.2 ^ 2
    let test (v : ℕ × ℕ) := (n v).Prime ∨ v.2 = 0 ∧ v.1.Prime ∧ v.1 % 4 = 3
    let S (x : ℕ) := (Icc 1 x.sqrt ×ˢ range (x.sqrt + 1)).filter (fun v ↦ n v ≤ x ∧ test v)
    let P (x r : ℕ) := (x.primesLE.filter (fun p ↦ p % 4 = r)).card
    let w (t : ℕ) : ℕ :=
      (if t = 2 then 1 else 0) + (if t.Prime ∧ t % 4 = 1 then 2 else 0) +
        (if t.sqrt ^ 2 = t ∧ t.sqrt.Prime ∧ t.sqrt % 4 = 3 then 1 else 0)
    let l := (List.range 10001).filter (fun t ↦ w t != 0)
    let pairs := l.zip l.tail
    (∀ x : ℕ,
        x ≤ 10000 →
          (S x).card = (if 2 ≤ x then 1 else 0) + 2 * P x 1 + P x.sqrt 3 ∧
            ∀ t ≤ x, ((S x).filter (fun v ↦ n v = t)).card = w t) ∧
      (∀ i : Fin 4,
          let x : ℕ := ![14, 100, 1000, 10000] i;
          P x 1 = ![2, 11, 80, 609] i ∧
            P x.sqrt 3 = ![1, 2, 6, 13] i ∧ (S x).card = ![6, 25, 167, 1232] i) ∧
        ((∀ a b : ℕ, 0 < a → (Prime (⟨a, b⟩ : GaussianInt) ↔ test (a, b))) →
            ∀ a b x : ℕ,
              (a, b) ∈ S x ↔ 0 < a ∧ a ^ 2 + b ^ 2 ≤ x ∧ Prime (⟨a, b⟩ : GaussianInt)) ∧
          (l.filter (fun t ↦ w t == 1)).length = 14 ∧
            (l.filter (fun t ↦ w t == 2)).length = 609 ∧
              (∀ v ∈ pairs, v.2 - v.1 ≤ 68) ∧
                pairs.filter (fun v ↦ v.2 - v.1 == 68) = [(9533, 9601)] := by
  intro n test s p w l pairs;
  refine ⟨fun x hx ↦ ⟨allCount x hx, fun _ ht ↦ fibres hx ht⟩, data, ?_, jumpChecks⟩
  intro h a b x; change (a, b) ∈ sector x ↔ _;
  simp only [sector, box, mem_filter, mem_product, mem_Icc, mem_range];
  change ((1 ≤ a ∧ a ≤ x.sqrt) ∧ b < x.sqrt + 1) ∧ (a ^ 2 + b ^ 2 ≤ x ∧ test (a, b)) ↔ _
  constructor
  · rintro ⟨⟨⟨ha, _⟩, _⟩, bound, hp⟩; exact ⟨ha, bound, (h _ _ ha).mpr hp⟩
  · rintro ⟨ha, bound, hp⟩;
    refine
      ⟨⟨⟨ha, Nat.le_sqrt'.mpr (by omega)⟩, Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (by omega))⟩,
        bound, (h _ _ ha).mp hp⟩

end MetaMathlibExt
