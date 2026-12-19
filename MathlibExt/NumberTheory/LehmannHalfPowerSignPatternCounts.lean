/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib

/-! # Sign patterns in Lehmann's half-power test -/
namespace MetaMathlibExt
namespace LehmannSigns
noncomputable section
open Finset
private abbrev fiber {R : Type*} [Monoid R] (m : ℕ) (a : R) :=
  { x : R // x ^ m = a }

private lemma oneCard (q m : ℕ) [NeZero q] [IsCyclic (ZMod q)ˣ] (T : m ≠ 0) :
    Nat.card (fiber m (1 : ZMod q)) = q.totient.gcd m := by
  let G := (powMonoidHom (α := (ZMod q)ˣ) m).ker
  let f : G → fiber m (1 : ZMod q) := fun u ↦ ⟨u.val.val, congrArg Units.val u.prop⟩
  have S : Function.Bijective f := by
    constructor
    · intro u v H; exact Subtype.ext (Units.ext (congrArg Subtype.val H))
    · intro z; have U := IsUnit.of_pow_eq_one z.prop T;
      use ⟨U.unit, Units.ext (by change (U.unit.val) ^ m = 1; rw [U.unit_spec, z.prop])⟩;
      exact Subtype.ext U.unit_spec
  rw [← Nat.card_congr (Equiv.ofBijective f S), IsCyclic.card_powMonoidHom_ker,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma gd (a b : ℕ) (B : 0 < b) :
    a.gcd (2 * b) - a.gcd b = if 2 ∣ (a / a.gcd b) then a.gcd b else 0 := by
  let g := a.gcd b; let x := a / g; let y := b / g;
  have V : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..);
  have W : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..);
  have C : x.Coprime y := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a B)
  have E : a.gcd (2 * b) = g * x.gcd 2 := by
    calc
      _ = (g * x).gcd (g * (y * 2)) := by rw [V, ← mul_assoc, W, mul_comm b 2]
      _ = _ := by
        rw [Nat.gcd_mul_left, Nat.gcd_comm x (y * 2), C.symm.gcd_mul_left_cancel,
          Nat.gcd_comm]
  rw [E]; change g * x.gcd 2 - g = if 2 ∣ x then g else 0; split_ifs with H
  · rw [Nat.gcd_eq_right H]; omega
  · have Z : x.Coprime 2 :=
      Nat.coprime_two_right.mpr
        (by
          simpa [even_iff_two_dvd] using
            (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp H)));
    rw [Z.gcd_eq_one]; simp

private lemma localSign (q e : ℕ) [NeZero q] [IsCyclic (ZMod q)ˣ] [Fact (2 < q)] (E : e ≠ 0) :
    Nat.card (fiber e (-1 : ZMod q)) =
      if 2 ∣ q.totient / (q.totient.gcd e) then q.totient.gcd e else 0 := by
  classical
  let f (m : ℕ) (a : ZMod q) : Finset (ZMod q) := univ.filter (fun x ↦ x ^ m = a)
  have cnt (m) (a) : (f m a).card = Nat.card (fiber m a) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have S : f 2 1 = {1, -1} := by
    apply Finset.eq_of_superset_of_card_ge
    · intro x H; simp only [mem_insert, mem_singleton] at H;
      rcases H with rfl | rfl <;> simp [f]
    · rw [cnt, oneCard q 2 (by decide), Finset.card_pair ZMod.neg_one_ne_one.symm];
      exact Nat.gcd_le_right _ (by decide)
  have U : f (2 * e) 1 = f e 1 ∪ f e (-1) := by
    ext x; simp only [f, mem_filter, mem_univ, true_and, mem_union];
    rw [mul_comm 2 e, pow_mul];
    have K : x ^ e ∈ f 2 1 ↔ x ^ e = 1 ∨ x ^ e = -1 := by rw [S]; simp
    simpa only [f, mem_filter, mem_univ, true_and] using K
  have D : Disjoint (f e 1) (f e (-1)) := by
    apply Finset.disjoint_left.mpr; intro z Z W;
    have A : z ^ e = 1 := (mem_filter.mp Z).2; have B : z ^ e = -1 := (mem_filter.mp W).2;
    exact ZMod.neg_one_ne_one (B.symm.trans A)
  have H := congrArg Finset.card U;
  rw [Finset.card_union_of_disjoint D, cnt, cnt, cnt, oneCard q _ (by positivity),
    oneCard q e E] at H;
  rw [← gd _ e (Nat.pos_of_ne_zero E)]; omega

private lemma cr {n : ℕ} (N : n ≠ 0) (e : ℕ) (a : ZMod n) :
    Nat.card (fiber e a) = ∏ p : ↥n.primeFactors, Nat.card (fiber e (ZMod.equivPi n N a p)) := by
  let h := ZMod.equivPi n N; rw [← Nat.card_pi]; apply Nat.card_congr;
  refine
    (h.toEquiv.subtypeEquiv (q := fun z ↦ ∀ i, (z i) ^ e = h a i) ?_).trans
      (Equiv.subtypePiEquivPi (p :=
        fun (i : ↥n.primeFactors) (z : ZMod (i.val ^ n.factorization i.val)) ↦ z ^ e = h a i))
  intro z; change z ^ e = a ↔ ∀ i, (h z i) ^ e = h a i; rw [← h.injective.eq_iff, map_pow];
  exact funext_iff

private lemma counts (n e : ℕ) (N : 1 < n) (O : Odd n) (E : e ≠ 0) :
    let m (p : ↥n.primeFactors) := (p.val ^ n.factorization p.val).totient;
    let d (p : ↥n.primeFactors) := (m p).gcd e
    Nat.card (fiber e (1 : ZMod n)) = ∏ p, d p ∧
      Nat.card (fiber e (-1 : ZMod n)) = (if ∀ p, 2 ∣ m p / d p then ∏ p, d p else 0) := by
  intro m d;
  have G (p : ↥n.primeFactors) :
    Nat.card (fiber e (1 : ZMod (p.val ^ n.factorization p.val))) = d p ∧
      Nat.card (fiber e (-1 : ZMod (p.val ^ n.factorization p.val))) =
        (if 2 ∣ m p / d p then d p else 0) :=
    by
    have P := Nat.prime_of_mem_primeFactors p.prop;
    have D := Nat.dvd_of_mem_primeFactors p.prop;
    have H : p.val ≠ 2 := (O.of_dvd_nat D).ne_two_of_dvd_nat (dvd_refl _);
    have A := P.factorization_pos_of_dvd (by omega : n ≠ 0) D;
    have L : 2 < p.val ^ n.factorization p.val :=
      lt_of_lt_of_le (by have := P.two_le; omega) (Nat.le_self_pow A.ne' _);
    let nz : NeZero (p.val ^ n.factorization p.val) := ⟨by omega⟩;
    let big : Fact (2 < p.val ^ n.factorization p.val) := ⟨L⟩;
    let cyc : IsCyclic (ZMod (p.val ^ n.factorization p.val))ˣ :=
      ZMod.isCyclic_units_of_prime_pow _ P H _;
    exact ⟨oneCard _ _ E, localSign _ _ E⟩
  rw [cr (by omega : n ≠ 0) e 1, cr (by omega : n ≠ 0) e (-1)];
  simp only [map_one, map_neg, Pi.one_apply, Pi.neg_apply]; constructor
  · exact prod_congr rfl fun i _ ↦ (G i).1
  · rw [← Fintype.prod_ite_zero]; exact prod_congr rfl fun i _ ↦ (G i).2

private lemma words {A R : Type*} [Fintype A] [CommRing R] (p m : A → Prop)
    [DecidablePred p] [DecidablePred m] (D : ∀ a, p a → ¬m a) (k : ℕ) (x : R) :
    (∑ v : Fin k → A,
        if (∀ i, p (v i) ∨ m (v i)) ∧ (∃ i, m (v i)) then
          x ^ ((univ.filter (fun i ↦ m (v i))).card)
        else 0) =
      ((Nat.card { a // p a } : R) + (Nat.card { a // m a } : R) * x) ^ k -
        (Nat.card { a // p a } : R) ^ k := by
  classical
  let a (z : A) : R := if p z then 1 else 0; let b (z : A) : R := if m z then x else 0
  have P : (∑ z, a z) = (Nat.card { z // p z } : R) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact sum_boole ..
  have M : (∑ z, b z) = (Nat.card { z // m z } : R) * x := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole (R := R) m univ, sum_mul];
    apply sum_congr rfl; intro z _; by_cases H : m z <;> simp [b, H]
  rw [← P, ← M, ← sum_add_distrib];
  have allsum (f : A → R) : (∑ z, f z) ^ k = ∑ v : Fin k → A, ∏ i, f (v i) := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      Fintype.prod_sum (fun _ : Fin k ↦ f)
  rw [allsum, allsum, ← sum_sub_distrib]; apply sum_congr rfl; intro v _
  have weight (z : A) : a z + b z = if p z ∨ m z then (if m z then x else 1) else 0 := by
    by_cases P : p z <;> by_cases M : m z <;> simp_all [a, b]
  simp_rw [weight]; change _ = _ - ∏ i, (if p (v i) then 1 else 0);
  rw [Fintype.prod_ite_zero, Fintype.prod_ite_zero, prod_ite];
  simp only [prod_const, one_pow, mul_one];
  split_ifs <;> simp_all

end
end LehmannSigns
open LehmannSigns Finset Polynomial

/-- **Sign patterns in Lehmann's half-power test.**

For an odd integer $n>1$, record the signs of the $(n-1)/2$ powers of an ordered list
of nonzero residue classes. Reject a list if any power is not a sign or every sign is
positive. If the positive and negative single counts are $P,M$, the generating polynomial
for the remaining lists of length $k$ is $(P+MX)^k-P^k$, with degree counting negative
positions. For each prime-power divisor in the factorization of $n$, take the gcd of its
totient with the exponent. Their product is $P$. The negative count is $P$ if each
totient divided by its gcd is even, and zero otherwise. Nonunits contribute neither sign.

Source: Victor Shoup, [A Computational Introduction to Number Theory and Algebra](https://shoup.net/ntb/ntb-v2.pdf#page=329),
second edition, §10.2, Exercise 10.4, p. 311. Probability bounds are posed as an exercise;
the exact sign counts and generating polynomial are derived here. -/
public theorem lehmann_half_power_sign_pattern_counts (n k : ℕ) (N : 1 < n) (O : Odd n) :
    let nz : NeZero n := ⟨by omega⟩;
    let e := (n - 1) / 2;
    let m (p : ↥n.primeFactors) := (p.val ^ n.factorization p.val).totient;
    let d (p : ↥n.primeFactors) := (m p).gcd e;
    let P := ∏ p, d p;
    let M := if ∀ p, 2 ∣ m p / d p then P else 0
    Nat.card { x : ZMod n // x ^ e = 1 } = P ∧
      Nat.card { x : ZMod n // x ^ e = -1 } = M ∧
        (∀ x : ZMod n, x ^ e = 1 ∨ x ^ e = -1 → IsUnit x) ∧
          (∑ v : Fin k → ZMod n,
              if (∀ i, v i ^ e = 1 ∨ v i ^ e = -1) ∧ (∃ i, v i ^ e = -1) then
                (X : ℤ[X]) ^ ((univ.filter (fun i ↦ v i ^ e = -1)).card)
              else 0) =
            ((P : ℤ[X]) + (M : ℤ[X]) * X) ^ k - (P : ℤ[X]) ^ k := by
  intro nz e m d P M; have B : 2 < n := by have h := O.ne_two_of_dvd_nat (dvd_refl n); omega
  let big : Fact (2 < n) := ⟨B⟩; have E : e ≠ 0 := by dsimp [e]; omega
  obtain ⟨H, J⟩ := counts n e N O E; refine ⟨H, J, ?_, ?_⟩
  · intro x T; apply (isUnit_pow_iff E).mp; rcases T with h | h <;> rw [h] <;> simp
  · have h :=
      words (R := ℤ[X]) (fun z : ZMod n ↦ z ^ e = 1) (fun z ↦ z ^ e = -1)
        (fun z A B ↦ ZMod.neg_one_ne_one (B.symm.trans A)) k X;
    rw [H, J] at h; exact h

end MetaMathlibExt
