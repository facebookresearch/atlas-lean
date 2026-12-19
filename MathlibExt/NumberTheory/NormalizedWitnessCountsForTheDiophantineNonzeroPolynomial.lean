/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.GCD
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Counting normalized Bézout witnesses for nonzero integers
-/

namespace NormalizedNonzero
open Finset
private abbrev W :=
  ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def poly (A : ℤ) (w : W) : ℤ :=
  let (b, c, p, q, r, s) := w
  (A - b * c) ^ 2 + (b * p + 2 * q - 1) ^ 2 + (c * r + 3 * s - 1) ^ 2

private def ok (A : ℤ) (w : W) : Prop :=
  let (_, _, p, _, r, _) := w
  0 ≤ p ∧ p < 2 ∧ 0 ≤ r ∧ r < 3 ∧ poly A w = 0

private def make (b c : ℤ) : W :=
  (b, c, 1, (1 - b) / 2, c % 3, (1 - c * (c % 3)) / 3)

private lemma canonical {A : ℤ} {w : W} :
    ok A w ↔ ∃ b c : ℤ, b * c = A ∧ b % 2 = 1 ∧ c % 3 ≠ 0 ∧ w = make b c := by
  obtain ⟨b, c, p, q, r, s⟩ := w
  change
    (0 ≤ p ∧
        p < 2 ∧
          0 ≤ r ∧
            r < 3 ∧
              (A - b * c) ^ 2 + (b * p + 2 * q - 1) ^ 2 + (c * r + 3 * s - 1) ^ 2 = 0) ↔
      _
  constructor
  · rintro ⟨pl, ph, rl, rh, z⟩
    have e : b * c = A := by
      nlinarith [sq_nonneg (b * p + 2 * q - 1), sq_nonneg (c * r + 3 * s - 1),
        sq_nonneg (A - b * c + 1), sq_nonneg (A - b * c - 1)]
    have g : b * p + 2 * q = 1 := by
      nlinarith [sq_nonneg (A - b * c), sq_nonneg (c * r + 3 * s - 1)]
    have f : c * r + 3 * s = 1 := by
      nlinarith [sq_nonneg (A - b * c), sq_nonneg (b * p + 2 * q - 1)]
    have pe : p = 1 := by interval_cases p <;> simp_all; omega
    subst p; rw [mul_one] at g
    have re : r = c % 3 := by interval_cases r <;> simp_all <;> omega
    have rn : c % 3 ≠ 0 := by
      intro h; rw [h] at re; rw [re, mul_zero, zero_add] at f
      omega
    have se : s = (1 - c * r) / 3 := by omega
    have qe : q = (1 - b) / 2 := by omega
    refine ⟨b, c, e, by omega, rn, ?_⟩; dsimp [make]; rw [qe, se, re]
  · rintro ⟨b', c', e, u, v, h⟩
    change
      (b, c, p, q, r, s) = (b', c', 1, (1 - b') / 2, c' % 3, (1 - c' * (c' % 3)) / 3) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    have cv : c % 3 = 1 ∨ c % 3 = 2 := by omega
    have f : c * (c % 3) + 3 * ((1 - c * (c % 3)) / 3) = 1 := by
      rcases cv with h | h <;> rw [h] <;> omega
    have g : b + 2 * ((1 - b) / 2) = 1 := by omega
    refine
      ⟨by decide, by decide, Int.emod_nonneg _ (by decide),
        Int.emod_lt_of_pos _ (by decide), ?_⟩
    rw [e, mul_one, g, f]; norm_num

private def signB (b : Bool) : ℤ :=
  if b then 1 else -1

private def build (A : ℤ) (j : ℕ) (v : Bool × ℕ) : W :=
  let b := signB v.1 * (3 ^ j * v.2)
  make b (A / b)

private lemma factors {B C i j N : ℕ} (u : B.Coprime 2) (v : C.Coprime 3)
    (eq : B * C = 2 ^ i * 3 ^ j * N) :
    ∃ d e : ℕ, B = 3 ^ j * d ∧ C = 2 ^ i * e ∧ d * e = N := by
  have da : 3 ^ j ∣ B * C := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have db : 2 ^ i ∣ B * C := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have ea : 3 ^ j ∣ B := (v.symm.pow_left _).dvd_of_dvd_mul_right da
  have eb : 2 ^ i ∣ C := (u.symm.pow_left _).dvd_of_dvd_mul_left db
  obtain ⟨d, rfl⟩ := ea; obtain ⟨e, rfl⟩ := eb; refine ⟨d, e, rfl, rfl, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ i * 3 ^ j by positivity)
  convert eq using 1; ring

private def cands (A : ℤ) (j N : ℕ) : Finset W :=
  (univ ×ˢ N.divisors).image (build A j)

private lemma ab (t : Bool) (j d : ℕ) : (signB t * (3 ^ j * d) : ℤ).natAbs = 3 ^ j * d :=
  by cases t <;> simp [signB, Int.natAbs_mul, Int.natAbs_pow]

private lemma ib (t : Bool) (j d : ℕ) :
    signB t * (3 ^ j * d : ℤ) =
      (if t then ((3 ^ j * d : ℕ) : ℤ) else -((3 ^ j * d : ℕ) : ℤ)) :=
  by cases t <;> simp [signB]

private lemma bij {A : ℤ} {i j N : ℕ} (nz : N ≠ 0) (hn : N.Coprime 6)
    (eq : A.natAbs = 2 ^ i * 3 ^ j * N) (w : W) : w ∈ cands A j N ↔ ok A w := by
  rw [canonical]
  simp only [cands, mem_image, mem_product, mem_univ, true_and, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨t, d⟩, ⟨hd, _⟩, rfl⟩; let b := signB t * (3 ^ j * d : ℤ); let e := N / d
    have de : d * e = N := Nat.mul_div_cancel' hd
    have dp : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero nz)
    have a0 : (3 ^ j * d : ℕ) ≠ 0 := by positivity
    have div : (3 ^ j * d) ∣ A.natAbs := ⟨2 ^ i * e, by rw [eq, ← de]; ring⟩
    have bd : b ∣ A := Int.natAbs_dvd_natAbs.mp (by simpa [b, ab] using div)
    have bc : b * (A / b) = A := by rw [mul_comm, Int.ediv_mul_cancel bd]
    have ca : (A / b).natAbs = 2 ^ i * e := by
      have z := congrArg Int.natAbs bc
      rw [Int.natAbs_mul, show b.natAbs = 3 ^ j * d from ab .., eq, ← de] at z
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero a0); convert z using 1; ring
    have cd := Nat.Coprime.coprime_dvd_left hd hn
    have ce :=
      Nat.Coprime.coprime_dvd_left (show e ∣ N from ⟨d, by rw [← de, mul_comm]⟩) hn
    have cop2 : (3 ^ j * d).Coprime 2 :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).mul_left
        (cd.coprime_dvd_right (by decide : 2 ∣ 6))
    have cop3 : (2 ^ i * e).Coprime 3 :=
      ((show Nat.Coprime 2 3 by decide).pow_left _).mul_left
        (ce.coprime_dvd_right (by decide : 3 ∣ 6))
    have n2 : ¬(2 : ℤ) ∣ b := by
      rw [← show ((2 : ℕ) : ℤ) = 2 from rfl, Int.natCast_dvd,
        show b.natAbs = 3 ^ j * d from ab ..]
      exact (Nat.prime_two.coprime_iff_not_dvd.mp cop2.symm)
    have n3 : ¬(3 : ℤ) ∣ A / b := by
      rw [← show ((3 : ℕ) : ℤ) = 3 from rfl, Int.natCast_dvd, ca]
      exact ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mp cop3.symm)
    exact ⟨b, A / b, bc, by omega, by omega, rfl⟩
  · rintro ⟨b, c, e, b2, c3, rfl⟩
    have co2 : b.natAbs.Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun h => (show ¬(2 : ℤ) ∣ b by omega) (Int.natCast_dvd.mpr h))).symm
    have co3 : c.natAbs.Coprime 3 :=
      ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
          (fun h => (show ¬(3 : ℤ) ∣ c by omega) (Int.natCast_dvd.mpr h))).symm
    obtain ⟨d, e', hb, hc, de⟩ := factors co2 co3 (by rw [← Int.natAbs_mul, e, eq])
    let t := decide (0 ≤ b)
    have absb : signB t * (3 ^ j * d : ℤ) = b := by
      rw [ib, ← hb]; by_cases h : 0 ≤ b
      · simpa only [t, decide_eq_true_eq, ite_eq_left h] using (Int.natAbs_of_nonneg h)
      · have n : b = -↑b.natAbs :=
          (Int.natAbs_eq_iff.mp (rfl : b.natAbs = b.natAbs)).resolve_left
            (by intro e; omega)
        simpa only [t, decide_eq_true_eq, ite_eq_right h] using n.symm
    refine ⟨(t, d), ⟨⟨e', de.symm⟩, nz⟩, ?_⟩; dsimp only [build, Prod.fst, Prod.snd]
    rw [absb, ← e, Int.mul_ediv_cancel_left _ (by omega : b ≠ 0)]

private lemma cardC {A : ℤ} {j N : ℕ} : (cands A j N).card = 2 * N.divisors.card := by
  unfold cands
  rw [Finset.card_image_iff.mpr ?_, card_product, card_univ]
  · rfl
  · intro ⟨t, d⟩ u ⟨v, e⟩ w h; have z := congrArg (fun x : W => x.1) h
    change signB t * (3 ^ j * d : ℤ) = signB v * (3 ^ j * e : ℤ) at z
    have ze := congrArg Int.natAbs z; rw [ab, ab] at ze
    have de : d = e := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) ze; subst e
    have mem : d ∈ N.divisors := (mem_product.mp u).2
    have dp :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp mem).1
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp mem).2)
    have bp : 0 < (3 ^ j * (d : ℤ)) := by positivity
    cases t <;> cases v <;> first | rfl | exfalso
    · simp only [signB, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul] at z
      linarith
    · simp only [signB, Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul] at z
      linarith

private lemma decN {A : ℤ} (h : A ≠ 0) :
    ∃ i j N : ℕ, N ≠ 0 ∧ N.Coprime 6 ∧ A.natAbs = 2 ^ i * 3 ^ j * N := by
  have a0 : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h
  obtain ⟨i, M, n2, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd a0 2 (by decide)
  have nz : M ≠ 0 := by intro z; rw [e, z, mul_zero] at a0; contradiction
  obtain ⟨j, N, n3, f⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 3 (by decide)
  have ne : N ≠ 0 := by intro z; rw [f, z, mul_zero] at nz; contradiction
  have co : N.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun d => n2 (f ▸ dvd_mul_of_dvd_right d _))).symm
  have v : N.Coprime 3 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr n3).symm
  exact ⟨i, j, N, ne, co.mul_right v, by rw [e, f, mul_assoc]⟩

private lemma height (w : W) (h : ok 119750400 w) :
    13365 ≤ max w.1.natAbs w.2.1.natAbs ∧
      (max w.1.natAbs w.2.1.natAbs = 13365 ↔ w.1.natAbs = 13365 ∧ w.2.1.natAbs = 8960) := by
  have z :=
    (bij (A := 119750400) (i := 8) (j := 5) (N := 1925) (by decide) (by decide)
          (by decide) w).mpr
      h
  exact
    (by decide +kernel :
        ∀ w ∈ cands 119750400 5 1925,
          13365 ≤ max w.1.natAbs w.2.1.natAbs ∧
            (max w.1.natAbs w.2.1.natAbs = 13365 ↔
              w.1.natAbs = 13365 ∧ w.2.1.natAbs = 8960))
      w z

/-- **How many normalized witnesses certify a nonzero integer?**
Consider $(A-bc)^2+(bp+2q-1)^2+(cr+3s-1)^2=0$ in integers, with
$0\le p<2$ and $0\le r<3$. Zero has no witnesses. If
$|A|=2^i3^jN$ and $\gcd(N,6)=1$, the normalized witnesses are in
bijection with a sign and a positive divisor $d$ of $N$. Explicitly,
$b=\pm3^jd$, $c=A/b$, $p=1$, $q=(1-b)/2$, $r=c\bmod3$ and
$s=(1-cr)/3$. Thus the count is $2\tau(N)$. At $A=119750400$ there are
$24$ witnesses. The least value of $\max(|b|,|c|)$ is $13365$, attained
precisely at the absolute pair $(13365,8960)$.

Source: B. Poonen, [Hilbert’s Tenth Problem over rings of number-theoretic interest](https://math.mit.edu/~poonen/papers/aws2003.pdf#page=4),
Example 6.3, p. 4. The polynomial defines the nonzero integers. The
normalization, witness counts and height minimum are derived here. -/
public theorem normalized_witness_counts_for_the_diophantine_nonzero_polynomial :
    let valid (A : ℤ) (w : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
      let (b, c, p, q, r, s) := w
      0 ≤ p ∧
        p < 2 ∧
          0 ≤ r ∧
            r < 3 ∧
              (A - b * c) ^ 2 + (b * p + 2 * q - 1) ^ 2 + (c * r + 3 * s - 1) ^ 2 = 0
    let ell (A : ℤ) (j : ℕ) (v : Bool × ℕ) :=
      let b : ℤ := (if v.1 then 1 else -1) * (3 ^ j * v.2)
      let c := A / b
      (b, c, 1, (1 - b) / 2, c % 3, (1 - c * (c % 3)) / 3)
    (∀ A : ℤ, (∃ w, valid A w) ↔ A ≠ 0) ∧
      (∀ (A : ℤ) (i j N : ℕ),
          N ≠ 0 →
            N.Coprime 6 →
              A.natAbs = 2 ^ i * 3 ^ j * N →
                (let S : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
                  (univ ×ˢ N.divisors).image (ell A j)
                (∀ w, w ∈ S ↔ valid A w) ∧ S.card = 2 * N.divisors.card)) ∧
        (Nat.card { w // valid 119750400 w } = 24) ∧
          IsLeast {v : ℕ | ∃ w, valid 119750400 w ∧ v = max w.1.natAbs w.2.1.natAbs}
              13365 ∧
            ∀ w,
              valid 119750400 w →
                (max w.1.natAbs w.2.1.natAbs = 13365 ↔
                  w.1.natAbs = 13365 ∧ w.2.1.natAbs = 8960) := by
  intro _ _
  have iff :=
    bij (A := 119750400) (i := 8) (j := 5) (N := 1925) (by decide) (by decide)
      (by decide)
  refine
    ⟨?_, fun _ _ _ _ nz hn eq => ⟨bij nz hn eq, cardC⟩, ?_, ?_, fun w h => (height w h).2⟩
  · intro A; constructor
    · rintro ⟨w, h⟩ rfl; obtain ⟨b, c, e, hb, hc, _⟩ := canonical.mp h
      rcases mul_eq_zero.mp e with h | h <;> subst_vars <;> omega
    · intro h; obtain ⟨i, j, N, nz, hn, eq⟩ := decN h
      refine
        ⟨_,
          (bij nz hn eq _).mp
            (mem_image.mpr
              ⟨(true, 1),
                mem_product.mpr ⟨mem_univ _, Nat.mem_divisors.mpr ⟨one_dvd _, nz⟩⟩, rfl⟩)⟩
  · change Nat.card { w // ok 119750400 w } = 24
    have e := Equiv.subtypeEquivRight (fun w => (iff w).symm)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, cardC]
    decide +kernel
  · have e :=
      (by decide +kernel :
        ∃ w ∈ cands 119750400 5 1925, max w.1.natAbs w.2.1.natAbs = 13365)
    obtain ⟨w, hw, h⟩ := e
    exact ⟨⟨w, (iff w).mp hw, h.symm⟩, fun v ⟨x, p, q⟩ => q.symm ▸ (height x p).1⟩


end NormalizedNonzero
