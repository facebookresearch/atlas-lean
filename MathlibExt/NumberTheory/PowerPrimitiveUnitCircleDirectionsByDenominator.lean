/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
public import Mathlib.NumberTheory.LSeries.Dirichlet
import MathlibExt.NumberTheory.LSeries.UnitaryDivisorPowers
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Tactic

/-! # Powering rational points on the unit circle -/

namespace MetaMathlibExt
namespace GaussianCirclePowers
open Finset GaussianInt
private abbrev G :=
  GaussianInt

private abbrev emb :=
  GaussianInt.toComplex

private abbrev N (z : G) :=
  z.norm.natAbs

private abbrev clears (n : ℕ) (x : ℂ) :=
  ∃ a : G, (n : ℂ) * x = emb a

private abbrev point (x : ℂ) :=
  Complex.normSq x = 1 ∧ ∃ n : ℕ, 0 < n ∧ clears n x

private noncomputable abbrev ht (x : ℂ) :=
  sInf {n : ℕ | 0 < n ∧ clears n x}

private abbrev lev (d : ℕ) :=
  { x : ℂ // point x ∧ ht x = d }

private abbrev allowed (d : ℕ) :=
  d ≠ 0 ∧ ∀ q ∈ d.primeFactors, q % 4 = 1

private def coeff (d : ℕ) :=
  if allowed d then 2 ^ d.primeFactors.card else 0

private lemma spec {x : ℂ} (X : point x) : 0 < ht x ∧ clears (ht x) x :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ clears n x}) X.2

private lemma minimal {x : ℂ} (X : point x) {d : ℕ} (D : clears d x) : ht x ∣ d := by
  obtain ⟨P, a, A⟩ := spec X; obtain ⟨b, B⟩ := D; apply Nat.dvd_of_mod_eq_zero; by_contra! H;
  have V : clears (d % ht x) x := by
    use b - ((d / ht x : ℕ) : G) * a;
    rw [map_sub, map_mul, map_natCast, ← A, ← B];
    have F := congrArg (fun n : ℕ ↦ (n : ℂ)) (Nat.mod_add_div d (ht x)); push_cast at F;
    linear_combination x * F
  have T : ht x ≤ d % ht x := Nat.sInf_le ⟨Nat.pos_of_ne_zero H, V⟩;
  exact (Nat.not_le_of_lt (Nat.mod_lt d P)) T

private lemma clears_iff {x : ℂ} (X : point x) (d : ℕ) : clears d x ↔ ht x ∣ d := by
  refine ⟨minimal X, ?_⟩; rintro ⟨k, rfl⟩; obtain ⟨a, A⟩ := (spec X).2; use (k : G) * a;
  rw [map_mul, map_natCast, ← A, Nat.cast_mul]; ring

private lemma ns (z : G) : Complex.normSq (emb z) = (N z : ℝ) := by
  rw [Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im];
  have H : (N z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
    rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg z)];
    simp [Zsqrtd.norm_def]; ring
  have F := congrArg (fun t : ℤ ↦ (t : ℝ)) H;
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_pow] at F; linear_combination -F

private lemma nc (n : ℕ) : Complex.normSq (n : ℂ) = (n : ℝ) ^ 2 := by
  simp [Complex.normSq_apply, pow_two]

private lemma numerator {x : ℂ} {d : ℕ} {a : G} (X : point x) (A : (d : ℂ) * x = emb a) :
    N a = d ^ 2 := by
  have F := congrArg Complex.normSq A;
  rw [Complex.normSq_mul, X.1, mul_one, nc, ns] at F; exact_mod_cast F.symm

private lemma frac {d : ℕ} {a : G} (D : 0 < d) (A : N a = d ^ 2) :
    point (emb a / d) ∧ clears d (emb a / d) := by
  have P : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr D.ne';
  have C : clears d (emb a / d) := ⟨a, by field_simp⟩; refine ⟨⟨?_, d, D, C⟩, C⟩;
  rw [Complex.normSq_div, ns, A, nc, Nat.cast_pow, div_self (by positivity)]

private lemma rotate {x y : ℂ} (X : point x) (Y : point y) : point (x * y) := by
  obtain ⟨a, A⟩ := (spec X).2; obtain ⟨b, B⟩ := (spec Y).2;
  refine
    ⟨by rw [Complex.normSq_mul, X.1, Y.1, one_mul], ht x * ht y,
      Nat.mul_pos (spec X).1 (spec Y).1, a * b, ?_⟩;
  rw [map_mul, ← A, ← B, Nat.cast_mul]; ring

private lemma conjPt {x : ℂ} (X : point x) : point (star x) := by
  obtain ⟨a, A⟩ := (spec X).2;
  refine ⟨by simpa using X.1, ht x, (spec X).1, star a, ?_⟩; simpa using congrArg star A

private lemma onePt : point 1 :=
  ⟨by simp, 1, by decide, 1, by simp⟩

private lemma powPt {x : ℂ} (X : point x) (k : ℕ) : point (x ^ k) := by
  induction k with
  | zero => simpa using onePt
  | succ k ih => simpa [pow_succ] using rotate ih X

private lemma testHt {x : ℂ} (X : point x) {d : ℕ} (D : 0 < d) {a : G}
    (A : (d : ℂ) * x = emb a) : ht x = d ↔ ∀ p ∈ d.primeFactors, ¬(p : G) ∣ a := by
  constructor
  · intro H p P; obtain ⟨q, Q⟩ := Nat.dvd_of_mem_primeFactors P;
    have hp := (Nat.prime_of_mem_primeFactors P).one_lt; rintro ⟨b, B⟩;
    have Z : clears q x := by
      use b;
      apply
        mul_left_cancel₀
          (show (p : ℂ) ≠ 0 from by exact_mod_cast (Nat.prime_of_mem_primeFactors P).ne_zero);
      rw [← mul_assoc, ← Nat.cast_mul, ← Q, A, B, map_mul, map_natCast]
    have K : 0 < q := Nat.pos_of_mul_pos_left (Q ▸ D);
    have L : d ≤ q := H ▸ Nat.sInf_le (s := {n : ℕ | 0 < n ∧ clears n x}) ⟨K, Z⟩; nlinarith
  · intro H; obtain ⟨q, Q⟩ := minimal X (show clears d x from ⟨a, A⟩); by_cases One : q = 1
    · simpa [One] using Q.symm
    · obtain ⟨p, P, V⟩ := Nat.exists_prime_and_dvd One; obtain ⟨b, B⟩ := (spec X).2;
      have K : a = (q : G) * b := by
        apply GaussianInt.toComplex_injective;
        rw [← A, Q, map_mul, map_natCast, ← B, Nat.cast_mul]; ring
      exact
        False.elim
          (H p (Nat.mem_primeFactors.mpr ⟨P, Q ▸ dvd_mul_of_dvd_right V _, D.ne'⟩)
            (K ▸ dvd_mul_of_dvd_left (map_dvd (Nat.castRingHom G) V) _))

private lemma twoRam (a : G) (D : 4 ∣ N a) : (2 : G) ∣ a := by
  have E : (N a : ℤ) = a.re * a.re + a.im * a.im := by
    rw [Int.natCast_natAbs, abs_of_nonneg (GaussianInt.norm_nonneg a)]; simp [Zsqrtd.norm_def]
  have V : (4 : ℤ) ∣ a.re * a.re + a.im * a.im :=
    E ▸ (by exact_mod_cast D : (4 : ℤ) ∣ (N a : ℤ))
  have U := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr V
  push_cast at U
  have finite : ∀ r s : ZMod 4, r * r + s * s = 0 → r.val % 2 = 0 ∧ s.val % 2 = 0 := by decide
  obtain ⟨R, S⟩ := finite _ _ U
  have R' := ZMod.val_intCast (n := 4) a.re; have S' := ZMod.val_intCast (n := 4) a.im;
  norm_num only [Nat.cast_ofNat] at R' S'
  have A : 2 ∣ a.re ∧ 2 ∣ a.im := by omega
  obtain ⟨⟨u, U⟩, ⟨v, V⟩⟩ := A; use (⟨u, v⟩ : G);
  apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, U, V]

private lemma heightPow {x : ℂ} (X : point x) (k : ℕ) : ht (x ^ k) = (ht x) ^ k := by
  rcases eq_or_ne k 0 with rfl | K
  · simp only [pow_zero];
    exact
      le_antisymm
        (Nat.sInf_le (s := {n : ℕ | 0 < n ∧ clears n (1 : ℂ)}) ⟨by decide, 1, by simp⟩)
        (spec onePt).1
  obtain ⟨D, a, A⟩ := spec X; have N := numerator X A; have no := (testHt X D A).mp rfl;
  have eq : (((ht x) ^ k : ℕ) : ℂ) * (x ^ k) = emb (a ^ k) := by
    push_cast;
    rw [← mul_pow, A, map_pow]
  apply (testHt (powPt X k) (pow_pos D k) eq).mpr; rw [Nat.primeFactors_pow _ K]; intro p P V;
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors P⟩;
  have hp := Nat.prime_of_mem_primeFactors P
  rcases eq_or_ne p 2 with rfl | H
  · apply no 2 P; apply twoRam; rw [N];
    exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors P) 2
  · rcases eq_or_ne (p % 4) 1 with S | S
    · obtain ⟨q, Q, T⟩ := gaussianInt_split_prime S;
      obtain ⟨F, R⟩ := gaussianInt_split_conj Q;
      have C :=
        (T.irreducible.isRelPrime_iff_not_dvd.mpr
            (fun d ↦
              gaussianInt_split_nonassociated Q S
                (T.irreducible.associated_of_dvd R.irreducible d).symm)).isCoprime;
      apply no p P; rw [F] at V ⊢;
      exact
        C.mul_dvd (T.dvd_of_dvd_pow ((dvd_mul_right ..).trans V))
          (R.dvd_of_dvd_pow ((dvd_mul_left ..).trans V))
    · have F : p % 4 = 3 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two H); omega
      exact
        no p P
          (((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr F).dvd_of_dvd_pow V)

private noncomputable abbrev af : ArithmeticFunction ℕ :=
  ⟨coeff, by simp [coeff, allowed]⟩

private lemma cmul : af.IsMultiplicative := by
  refine ⟨by simp [af, coeff, allowed], fun {m n} C ↦ ?_⟩;
  change coeff (m * n) = coeff m * coeff n
  rcases eq_or_ne m 0 with rfl | M
  · simp [coeff, allowed]
  rcases eq_or_ne n 0 with rfl | L
  · simp [coeff, allowed]
  have V : allowed (m * n) ↔ allowed m ∧ allowed n := by
    simp only [allowed, mul_ne_zero M L, M, L, ne_eq, not_false_eq_true, true_and,
      C.primeFactors_mul, mem_union];
    aesop
  simp only [coeff, V, C.primeFactors_mul, card_union_of_disjoint C.disjoint_primeFactors,
    pow_add];
  split_ifs <;> simp_all

private lemma cpp {p : ℕ} (P : p.Prime) (k : ℕ) :
    coeff (p ^ (k + 1)) = (if p % 4 = 1 then 2 else 0) := by
  simp [coeff, allowed, Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) P, P.ne_zero]

private lemma normCount (d : ℕ) (D : d ≠ 0) :
    Nat.card { a : G // N a = d ^ 2 } = 4 * ∑ h ∈ d.divisors, coeff h := by
  have T (d : ℕ) (D : d ≠ 0) :
    SumSquares.divChiSum (d ^ 2) = (∑ h ∈ d.divisors, coeff h : ℕ) := by
    induction d using Nat.recOnPosPrimePosCoprime with
    | zero => contradiction
    | one => simp [SumSquares.divChiSum_one, coeff, allowed]
    | coprime a b A B C ha
      hb =>
      have V := (ArithmeticFunction.isMultiplicative_zeta.mul cmul).map_mul_of_coprime C
      simp only [ArithmeticFunction.zeta_mul_apply] at V;
      rw [mul_pow, SumSquares.divChiSum_mul_of_coprime (C.pow 2 2), ha (by omega),
        hb (by omega)];
      exact_mod_cast V.symm
    | prime_pow p e P
      E =>
      rw [← pow_mul, Nat.sum_divisors_prime_pow P, sum_range_succ']; simp_rw [cpp P];
      simp only [pow_zero, show coeff 1 = 1 by simp [coeff, allowed], sum_const, card_range,
        nsmul_eq_mul];
      rcases eq_or_ne p 2 with rfl | P2
      · simp [SumSquares.divChiSum_prime_pow_two]
      · by_cases X : p % 4 = 1
        · simp [SumSquares.divChiSum_prime_pow_split P X, X]
        · have Y : p % 4 = 3 := by have := Nat.odd_iff.mp (P.odd_of_ne_two P2); omega
          simp [SumSquares.divChiSum_prime_pow_inert P Y, X]
  have J :=
    SumSquares.representationNumber_two_jacobi_count (d ^ 2)
      (Nat.pos_of_ne_zero (pow_ne_zero _ D));
  rw [SumSquares.representationNumber_two_eq,
    Fintype.card_congr (SumSquares.pairEquivGaussianNormFiber _)] at J;
  change _ = 4 * SumSquares.divChiSum _ at J; rw [T d D] at J; rw [Nat.card_eq_fintype_card];
  exact_mod_cast J

private noncomputable def fractions (d : ℕ) (D : 0 < d) :
    { a : G // N a = d ^ 2 } ≃ { x : ℂ // point x ∧ clears d x } := by
  let f (a : { a : G // N a = d ^ 2 }) : { x : ℂ // point x ∧ clears d x } :=
    ⟨emb a.val / d, frac D a.prop⟩
  apply Equiv.ofBijective f; constructor
  · intro a b E; apply Subtype.ext; apply GaussianInt.toComplex_injective;
    exact (div_left_inj₀ (by exact_mod_cast D.ne' : (d : ℂ) ≠ 0)).mp (congrArg Subtype.val E)
  · rintro ⟨x, X, a, A⟩; use ⟨a, numerator X A⟩; apply Subtype.ext; change emb a / d = x;
    rw [← A]; field_simp [Nat.cast_ne_zero.mpr D.ne']

private lemma finiteLev (d : ℕ) : Finite (lev d) := by
  rcases eq_or_ne d 0 with rfl | D
  · have : IsEmpty (lev 0) := ⟨fun a ↦ (spec a.prop.1).1.ne' a.prop.2⟩; infer_instance
  · let e := fractions d (Nat.pos_of_ne_zero D);
    let f (v : lev d) : { x : ℂ // point x ∧ clears d x } :=
      ⟨v.val, v.prop.1, Eq.mp (congrArg (fun n ↦ clears n v.val) v.prop.2) (spec v.prop.1).2⟩;
    exact
      Finite.of_injective (fun v ↦ e.symm (f v))
        (fun a b H ↦
          Subtype.ext
            (congrArg (fun t : { x : ℂ // point x ∧ clears d x } ↦ t.val)
              (e.symm.injective H)))

private lemma levCount (d : ℕ) : Nat.card (lev d) = 4 * coeff d := by
  classical
  have all (n : ℕ) (D : 0 < n) :
    ∑ h ∈ n.divisors, Nat.card (lev h) = ∑ h ∈ n.divisors, 4 * coeff h := by
    let _ (j : n.divisors) : Finite (lev j.val) := finiteLev _;
    let e : { x : ℂ // point x ∧ clears n x } ≃ (Σ h : n.divisors, lev h.val) :=
      {
        toFun := fun x ↦
          ⟨⟨ht x.val, Nat.mem_divisors.mpr ⟨minimal x.prop.1 x.prop.2, D.ne'⟩⟩, x.val,
            x.prop.1, rfl⟩,
        invFun := fun ⟨h, x⟩ ↦
          ⟨x.val, x.prop.1,
            (clears_iff x.prop.1 n).mpr (x.prop.2.symm ▸ (Nat.mem_divisors.mp h.prop).1)⟩,
        left_inv := fun _ ↦ rfl,
        right_inv := by rintro ⟨⟨h, H⟩, x, X, E⟩; change ht x = h at E; subst h; rfl }
    have H := Nat.card_congr ((fractions n D).trans e);
    rw [Nat.card_sigma, Finset.sum_coe_sort n.divisors (fun h ↦ Nat.card (lev h)),
      normCount n D.ne', mul_sum] at H;
    exact H.symm
  induction d using Nat.strong_induction_on with
  | ind d I =>
    rcases eq_or_ne d 0 with rfl | D
    · have : IsEmpty (lev 0) := ⟨fun a ↦ (spec a.prop.1).1.ne' a.prop.2⟩;
      simp [Nat.card_of_isEmpty, coeff, allowed]
    · have A := all d (Nat.pos_of_ne_zero D); have H := Nat.mem_divisors.mpr ⟨dvd_refl d, D⟩;
      rw [← sum_erase_add _ _ H, ← sum_erase_add _ _ H] at A;
      have V :=
        sum_congr (s₁ := d.divisors.erase d) rfl
          (fun q h ↦
            I q
              (lt_of_le_of_ne
                (Nat.le_of_dvd (Nat.pos_of_ne_zero D)
                  (Nat.mem_divisors.mp (mem_erase.mp h).2).1)
                (mem_erase.mp h).1));
      omega

private lemma validAt {x : ℂ} (X : point x) : allowed (ht x) := by
  have Y : Nonempty (lev (ht x)) := ⟨x, X, rfl⟩;
  have T := Nat.card_pos_iff.mpr ⟨Y, finiteLev _⟩; rw [levCount, coeff] at T;
  split_ifs at T with K
  · exact K
  · omega

private def tor (i : Fin 4) : ℂ :=
  Complex.I ^ i.val

private lemma torFour (i : Fin 4) : tor i ^ 4 = 1 := by
  rw [tor, pow_right_comm, Complex.I_pow_four, one_pow]

private lemma torInj : Function.Injective tor := by
  intro i j;
  fin_cases i <;> fin_cases j <;> norm_num [tor, Complex.I_sq, pow_succ, Complex.ext_iff]

private lemma torGroup (x : ℂ) : (point x ∧ ht x = 1) ↔ ∃ i : Fin 4, tor i = x := by
  constructor
  · rintro ⟨X, H⟩; obtain ⟨a, A⟩ := (spec X).2; rw [H, Nat.cast_one, one_mul] at A;
    have N := numerator X (d := 1) (a := a) (by simpa using A);
    have U := gaussianInt_isUnit_iff a |>.mp (Zsqrtd.norm_eq_one_iff.mp (by simpa using N));
    rcases U with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [tor, A]⟩
    · exact ⟨2, by simp [tor, A]⟩
    · exact ⟨1, by simp [tor, A, emb, GaussianInt.toComplex_def']⟩
    · exact ⟨3, by norm_num [tor, A, emb, GaussianInt.toComplex_def', pow_succ, Complex.I_sq]⟩
  · rintro ⟨i, rfl⟩;
    have ptI : point Complex.I :=
      ⟨by simp, 1, by decide, ⟨0, 1⟩, by simp [emb, GaussianInt.toComplex_def']⟩;
    have X := powPt ptI i.val; refine ⟨X, ?_⟩; have D := heightPow X 4;
    change ht (tor i ^ 4) = ht (tor i) ^ 4 at D; rw [torFour i] at D;
    have O : ht 1 = 1 := by simpa using heightPow onePt 0
    rw [O] at D; exact (Nat.pow_eq_one.mp D.symm).resolve_right (by decide)

private lemma torCancel {x y : ℂ} (X : point x) (Y : point y) {k : ℕ} (K : 0 < k)
    (E : x ^ k = y ^ k) : ∃ i : Fin 4, tor i * y = x ∧ tor i ^ k = 1 := by
  have J : y * star y = 1 := by
    rw [show star y = (starRingEnd ℂ) y from rfl, Complex.mul_conj, Y.1, Complex.ofReal_one]
  let u := x * star y; have U := rotate X (conjPt Y);
  have e : u ^ k = 1 := by
    rw [show u = x * star y from rfl, mul_pow, E, ← mul_pow, J, one_pow]
  have H := heightPow U k; change ht (u ^ k) = (ht u) ^ k at H;
  rw [e, show ht 1 = 1 by simpa using heightPow onePt 0] at H;
  obtain ⟨i, I⟩ := (torGroup u).mp ⟨U, (Nat.pow_eq_one.mp H.symm).resolve_right K.ne'⟩; use i;
  rw [I];
  exact ⟨by change (x * star y) * y = x; rw [mul_right_comm, mul_assoc, J, mul_one], e⟩

private abbrev roots (y : ℂ) (k : ℕ) :=
  { x : ℂ // point x ∧ x ^ k = y }

private abbrev imageAt (d k : ℕ) :=
  { y : ℂ // point y ∧ ht y = d ∧ Nonempty (roots y k) }

private abbrev dirs (d : ℕ) :=
  { y : ℂ // ∃ x : lev d, x.val ^ 4 = y }

private lemma kernelCard (k : ℕ) : Nat.card { i : Fin 4 // tor i ^ k = 1 } = (Nat.gcd 4 k) := by
  classical
  have test (i : Fin 4) : tor i ^ k = 1 ↔ i.val * (k % 4) % 4 = 0 := by
    rw [pow_eq_pow_mod k (torFour i), tor, ← pow_mul,
      pow_eq_pow_mod (i.val * (k % 4)) Complex.I_pow_four];
    let j : Fin 4 := ⟨_, Nat.mod_lt (i.val * (k % 4)) (by decide)⟩;
    change tor j = tor 0 ↔ j.val = 0;
    exact ⟨fun h ↦ congrArg Fin.val (torInj h), fun h ↦ congrArg tor (Fin.ext h)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight test), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.gcd_rec];
  have R :
    ∀ q : Fin 4, (univ.filter (fun i : Fin 4 ↦ i.val * q.val % 4 = 0)).card = q.val.gcd 4 :=
    by decide
  exact R ⟨k % 4, Nat.mod_lt _ (by decide)⟩

private lemma nonzero {x : ℂ} (X : point x) : x ≠ 0 := by
  rintro rfl; have H := X.1;
  norm_num at H

private lemma fiberCard {k : ℕ} (K : 0 < k) {y : ℂ} (Y : Nonempty (roots y k)) :
    Nat.card (roots y k) = (Nat.gcd 4 k) := by
  classical
  obtain ⟨⟨z, Z, rfl⟩⟩ := Y;
  let f (i : { i : Fin 4 // tor i ^ k = 1 }) : roots (z ^ k) k :=
    ⟨tor i.val * z, rotate ((torGroup _).mpr ⟨_, rfl⟩).1 Z, by rw [mul_pow, i.prop, one_mul]⟩
  have inj : Function.Injective f := fun a b E ↦
    Subtype.ext (torInj (mul_right_cancel₀ (nonzero Z) (congrArg Subtype.val E)))
  have sur : Function.Surjective f := by
    rintro ⟨x, X, U⟩;
    obtain ⟨i, A, B⟩ := torCancel X Z K U; exact ⟨⟨i, B⟩, Subtype.ext A⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm.trans (kernelCard _)

private lemma imgCard (h k : ℕ) (K : 0 < k) :
    Nat.card (imageAt (h ^ k) k) * (Nat.gcd 4 k) = 4 * coeff h := by
  classical
  let _ := finiteLev h; let _ := Fintype.ofFinite (lev h);
  let f (v : lev h) : imageAt (h ^ k) k :=
    ⟨v.val ^ k, powPt v.prop.1 k, (heightPow v.prop.1 k).trans (congrArg (· ^ k) v.prop.2),
      ⟨v.val, v.prop.1, rfl⟩⟩
  have htR (y : imageAt (h ^ k) k) (x : roots y.val k) : ht x.val = h :=
    Nat.pow_left_injective K.ne'
      ((heightPow x.prop.1 k).symm.trans ((congrArg ht x.prop.2).trans y.prop.2.1))
  have sur : Function.Surjective f := by
    intro v; obtain ⟨x⟩ := v.prop.2.2;
    exact ⟨⟨x.val, x.prop.1, htR v x⟩, Subtype.ext x.prop.2⟩
  let _ := Finite.of_surjective f sur; let _ := Fintype.ofFinite (imageAt (h ^ k) k)
  have fibers (v : imageAt (h ^ k) k) : Nat.card { x : lev h // f x = v } = (Nat.gcd 4 k) := by
    let e : { x : lev h // f x = v } ≃ roots v.val k :=
      { toFun := fun x ↦ ⟨x.val.val, x.val.prop.1, congrArg Subtype.val x.prop⟩,
        invFun := fun x ↦ ⟨⟨x.val, x.prop.1, htR v x⟩, Subtype.ext x.prop.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr e).trans (fiberCard K v.prop.2.2)
  have H := Nat.card_congr (Equiv.sigmaFiberEquiv f); rw [Nat.card_sigma, levCount] at H;
  simpa only [fibers, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.cast_id] using H

private def dirEquiv (d : ℕ) : dirs d ≃ imageAt (d ^ 4) 4 :=
  Equiv.subtypeEquivRight
    (by
      intro y; constructor
      · rintro ⟨x, rfl⟩;
        exact
          ⟨powPt x.prop.1 _, (heightPow x.prop.1 _).trans (congrArg (· ^ 4) x.prop.2),
            ⟨x.val, x.prop.1, rfl⟩⟩
      · rintro ⟨_, H, ⟨x, X, E⟩⟩;
        exact
          ⟨⟨x, X,
              Nat.pow_left_injective (by decide : 4 ≠ 0)
                ((heightPow X 4).symm.trans ((congrArg ht E).trans H))⟩,
            E⟩)

private lemma dirCard (d : ℕ) : Nat.card (dirs d) = coeff d := by
  have H := imgCard d 4 (by decide); rw [← Nat.card_congr (dirEquiv d)] at H; norm_num at H;
  omega

private lemma dirFinite (d : ℕ) : Finite (dirs d) := by
  let _ := finiteLev d;
  exact
    Finite.of_surjective (fun x : lev d ↦ (⟨x.val ^ 4, x, rfl⟩ : dirs d))
      (fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩)

private lemma coeffPow (h k : ℕ) (K : 0 < k) : coeff (h ^ k) = coeff h := by
  have P := Nat.primeFactors_pow h K.ne'
  have A : allowed (h ^ k) ↔ allowed h := by
    unfold allowed; rw [P]; constructor
    · rintro ⟨Z, F⟩; exact ⟨fun H ↦ Z (by rw [H, zero_pow K.ne']), F⟩
    · rintro ⟨Z, F⟩; exact ⟨pow_ne_zero _ Z, F⟩
  by_cases H : allowed h
  · simp only [coeff, ite_eq_left H, ite_eq_left (A.mpr H), P]
  · simp only [coeff, ite_eq_right H, ite_eq_right (fun B ↦ H (A.mp B))]

private lemma clsSur (d k : ℕ) (K : 0 < k) (z : dirs (d ^ k)) :
    ∃ t : dirs d, t.val ^ k = z.val := by
  classical
  let _ := dirFinite d; let _ := dirFinite (d ^ k); let _ := Fintype.ofFinite (dirs d);
  let _ := Fintype.ofFinite (dirs (d ^ k))
  let f (u : dirs d) : dirs (d ^ k) :=
    ⟨u.val ^ k, by
      obtain ⟨v, V⟩ := u.prop;
      use
        ⟨v.val ^ k, powPt v.prop.1 _,
          (heightPow v.prop.1 _).trans (congrArg (· ^ k) v.prop.2)⟩;
      rw [← V, pow_right_comm]⟩
  have inj : Function.Injective f := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ H; apply Subtype.ext;
    have W := congrArg Subtype.val H; change (x.val ^ 4) ^ k = (y.val ^ 4) ^ k at W;
    rw [← pow_mul, ← pow_mul] at W;
    obtain ⟨i, F, _⟩ := torCancel x.prop.1 y.prop.1 (Nat.mul_pos (by decide : 0 < 4) K) W;
    change x.val ^ 4 = y.val ^ 4; rw [← F, mul_pow, torFour, one_mul]
  have C : Fintype.card (dirs d) = Fintype.card (dirs (d ^ k)) := by
    simp only [← Nat.card_eq_fintype_card, dirCard, coeffPow _ _ K]
  obtain ⟨v, V⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, C⟩).2 z;
  exact ⟨v, congrArg Subtype.val V⟩

private abbrev g (d : ℕ) :=
  d.primeFactors.gcd (fun p ↦ d.factorization p)

private lemma powExists (d k : ℕ) (D : d ≠ 0) : k ∣ g d ↔ ∃ h : ℕ, h ^ k = d := by
  rw [g, Finset.dvd_gcd_iff]; constructor
  · intro H; let h := ∏ p ∈ d.primeFactors, p ^ (d.factorization p / k); use h;
    apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization D).symm; dsimp only [h];
    rw [← prod_pow]; apply prod_congr rfl; intro p P;
    rw [← pow_mul, Nat.div_mul_cancel (H p P)]
  · rintro ⟨h, rfl⟩ p _; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul];
    exact dvd_mul_right ..

private abbrev prim (y : ℂ) :=
  ∀ k : ℕ, 1 < k → ¬∃ x : ℂ, point x ∧ (x ^ 4) ^ k = y

private lemma clsIff {d k : ℕ} (D : d ≠ 0) (K : 0 < k) (y : dirs d) :
    (∃ x : ℂ, point x ∧ (x ^ 4) ^ k = y.val) ↔ k ∣ g d := by
  rw [powExists _ _ D]; obtain ⟨v, V⟩ := y.prop; constructor
  · rintro ⟨x, X, E⟩; use ht x; apply Nat.pow_left_injective (by decide : 4 ≠ 0);
    change (ht x ^ k) ^ 4 = d ^ 4
    calc
      _ = ht ((x ^ 4) ^ k) := by rw [heightPow (powPt X 4), heightPow X, pow_right_comm]
      _ = ht (v.val ^ 4) := congrArg ht (E.trans V.symm)
      _ = _ := (heightPow v.prop.1 _).trans (congrArg (· ^ 4) v.prop.2)
  · rintro ⟨h, T⟩; obtain ⟨w, W⟩ := clsSur h k K (⟨y.val, by rw [T]; exact y.prop⟩);
    obtain ⟨x, X⟩ := w.prop; exact ⟨x.val, x.prop.1, by rw [X]; exact W⟩

private lemma primIff {d : ℕ} (D : 1 < d) (y : dirs d) : prim y.val ↔ g d = 1 := by
  constructor
  · intro P; by_contra H; obtain ⟨p, Q, V⟩ := Nat.exists_prime_and_dvd H;
    exact P p Q.one_lt ((clsIff (by omega) Q.pos y).mpr V)
  · intro H k K W; have A := (clsIff (by omega) (by omega) y).mp W; rw [H] at A;
    have := Nat.dvd_one.mp A; omega

private def primitiveCoeff (d : ℕ) :=
  if 1 < d ∧ g d = 1 then coeff d else 0

private lemma primitiveCard (d : ℕ) :
    Nat.card { y : dirs d // 1 < d ∧ prim y.val } = primitiveCoeff d := by
  classical
  let _ := dirFinite d; let _ := Fintype.ofFinite (dirs d); by_cases D : 1 < d
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
    by_cases H : g d = 1 <;>
      simp [D, primIff D, H, primitiveCoeff, ← Nat.card_eq_fintype_card, dirCard]
  · have : IsEmpty { y : dirs d // 1 < d ∧ prim y.val } := ⟨fun y ↦ D y.prop.1⟩;
    simp [primitiveCoeff, D]

private lemma imgResult (d k : ℕ) (D : 0 < d) (K : 0 < k) :
    Nat.card (imageAt d k) =
      (if allowed d ∧ k ∣ g d then (4 / ((Nat.gcd 4 k))) * 2 ^ d.primeFactors.card else 0) := by
  by_cases H : allowed d ∧ k ∣ g d
  · rw [ite_eq_left H]; obtain ⟨h, T⟩ := (powExists d k D.ne').mp H.2;
    have C := imgCard h k K; rw [T, ← coeffPow h k K, T, coeff, ite_eq_left H.1] at C;
    have G := Nat.gcd_dvd_left 4 k;
    have P : 0 < (Nat.gcd 4 k) := Nat.gcd_pos_of_pos_left k (by decide);
    apply Nat.eq_of_mul_eq_mul_right P; rw [C, mul_right_comm, Nat.div_mul_cancel G]
  · rw [ite_eq_right H];
    have : IsEmpty (imageAt d k) :=
      ⟨fun ⟨y, Y, Ht, ⟨x, X, E⟩⟩ ↦
        H
          ⟨Ht ▸ validAt Y,
            (powExists _ _ D.ne').mpr
              ⟨ht x, (heightPow X k).symm.trans ((congrArg ht E).trans Ht)⟩⟩⟩;
    exact Nat.card_of_isEmpty

open Complex ArithmeticFunction
private noncomputable abbrev chi : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private noncomputable abbrev F (s : ℂ) :=
  riemannZeta s * LSeries (fun n : ℕ ↦ chi n) s / ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s))

private lemma zSeries (s : ℂ) (S : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (coeff n : ℂ)) s (F s) := by
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re S); let f (n : ℕ) : ℂ := coeff n;
  let t := LSeries.term f s
  have T (n : ℕ) : t n = (coeff n : ℂ) * z n := by
    simp [t, f, z, riemannZetaSummandHom, LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re S),
      Complex.cpow_neg, div_eq_mul_inv]
  have bound (n : ℕ) : coeff n ≤ 2 ^ n.primeFactors.card := by rw [coeff]; split_ifs <;> simp
  have hs : Summable t := by
    have hs := (LSeriesHasSum_two_pow_omega S).summable.norm;
    apply hs.of_norm_bounded; intro n; apply LSeries.norm_term_le;
    simp only [f, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]; exact_mod_cast bound n
  have H :=
    EulerProduct.eulerProduct_hasProd (f := t)
      (by rw [T, map_one, show coeff 1 = 1 from by simp [coeff, allowed]]; simp)
      (fun {m n} h ↦ by
        have W := cmul.map_mul_of_coprime h;
        change coeff (m * n) = coeff m * coeff n at W; rw [T, T, T, map_mul, W, Nat.cast_mul];
        ring)
      hs.norm (LSeries.term_zero ..)
  have small (p : Nat.Primes) : ‖z p‖ < 1 := by
    change ‖(p.val : ℂ) ^ (-s)‖ < 1;
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re];
    apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt); linarith
  have localEq (p : Nat.Primes) :
    (∑' e : ℕ, t (p.val ^ e)) =
      1 + (if p.val % 4 = 1 then (2 : ℂ) else 0) * z p * (1 - z p)⁻¹ :=
    by
    apply HasSum.tsum_eq; apply (hasSum_nat_add_iff' 1).mp;
    rw [sum_range_one, pow_zero, T, map_one, show coeff 1 = 1 from by simp [coeff, allowed]];
    simp only [Nat.cast_one, one_mul, add_sub_cancel_left];
    apply
      ((hasSum_geometric_of_norm_lt_one (small p)).mul_left
          ((if p.val % 4 = 1 then (2 : ℂ) else 0) * z p)).congr_fun;
    intro e; rw [T, cpp p.prop, map_pow, pow_succ]; split_ifs <;> push_cast <;> ring
  have H2 : 1 < (2 * s).re := by rw [two_mul, Complex.add_re]; linarith
  let p2 : Nat.Primes := ⟨2, by decide⟩;
  have plus (p : Nat.Primes) : 1 + z p ≠ 0 := by
    intro E; have V : z p = -1 := by linear_combination E
    have h := small p; rw [V, norm_neg, norm_one] at h; exact lt_irrefl _ h
  have Y := H.mul ((hasProd_ite_eq p2 (1 + z p2)).mul (riemannZeta_eulerProduct_hasProd H2));
  have B := (riemannZeta_eulerProduct_hasProd S).mul (chi.LSeries_eulerProduct_hasProd S)
  apply LSeriesHasSum_iff.mpr;
  refine
    ⟨hs, (eq_div_iff (mul_ne_zero (plus p2) (riemannZeta_ne_zero_of_one_lt_re H2))).mpr ?_⟩;
  apply Y.unique; apply B.congr_fun; intro p
  let x := z p;
  have E : ((p.val : ℂ) ^ (-(2 * s))) = x ^ 2 := by
    change _ = ((p.val : ℂ) ^ (-s)) ^ 2;
    rw [← Complex.cpow_nat_mul]; congr 1; ring
  have X : 1 - x ≠ 0 :=
    sub_ne_zero.mpr
      (fun h ↦ by
        have L := small p; change ‖x‖ < 1 at L; rw [← h, norm_one] at L;
        exact lt_irrefl _ L)
  rw [localEq, E, show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; symm;
  change
    _ = (1 + _ * x * (1 - x)⁻¹) * ((if p = p2 then 1 + z p2 else 1) * ((1 - x) * (1 + x))⁻¹)
  by_cases P : p = p2
  · subst p;
    have C : chi (p2.val : ZMod 4) = 0 := by
      change ((ZMod.χ₄ (2 : ZMod 4) : ℤ) : ℂ) = 0;
      rw [show ZMod.χ₄ (2 : ZMod 4) = 0 by decide]; simp
    rw [C]; change _ = (1 + _ * x * (1 - x)⁻¹) * ((if p2 = p2 then 1 + x else 1) * _);
    simp only [ite_true, show ¬p2.val % 4 = 1 by decide, ite_false, zero_mul, add_zero,
      sub_zero, inv_one, mul_one, one_mul];
    change (1 - x)⁻¹ = (1 + x) * ((1 - x) * (1 + x))⁻¹; have W : 1 + x ≠ 0 := plus p2;
    field_simp [X, W]
  · have Q : p.val ≠ 2 := fun h ↦ P (Subtype.ext h); have W : 1 + x ≠ 0 := plus p;
    by_cases J : p.val % 4 = 1
    · have C : chi (p.val : ZMod 4) = 1 := by simp [chi, ZMod.χ₄_nat_one_mod_four J]
      simp only [C, J, P, ite_true, ite_false, one_mul]; change (1 - x)⁻¹ * (1 - x)⁻¹ = _;
      field_simp [X, W]; ring
    · have J' : p.val % 4 = 3 := by have := Nat.odd_iff.mp (p.prop.odd_of_ne_two Q); omega
      have C : chi (p.val : ZMod 4) = -1 := by simp [chi, ZMod.χ₄_nat_three_mod_four J']
      simp only [C, J, P, ite_false, zero_mul, add_zero, one_mul, neg_one_mul,
        sub_neg_eq_add];
      change (1 - x)⁻¹ * (1 + x)⁻¹ = _; rw [mul_inv_rev]; ring

private noncomputable abbrev wt (s : ℝ) (d : ℕ) :=
  (d : ℝ) ^ (-s)

private lemma realSeries (s : ℝ) (S : 1 < s) :
    HasSum (fun n : ℕ ↦ (coeff n : ℝ) * wt s n) (F s).re := by
  have H := Complex.hasSum_re (zSeries s S); apply H.congr_fun; intro n;
  rw [LSeries.term_of_ne_zero' (by exact_mod_cast (by linarith : s ≠ 0) : (s : ℂ) ≠ 0)];
  have eq : (((coeff n : ℝ) * wt s n : ℝ) : ℂ) = (coeff n : ℂ) / (n : ℂ) ^ (s : ℂ) := by
    simp [wt, Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_cpow (Nat.cast_nonneg n),
      div_eq_mul_inv]
  rw [← eq, Complex.ofReal_re]

private abbrev exponentMap (b : ℕ × ℕ) :=
  (b.1 + 2) ^ (b.2 + 1)

private lemma nzG {d : ℕ} (D : 1 < d) : g d ≠ 0 := by
  obtain ⟨p, P, H⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1);
  have Z :=
    Finset.gcd_dvd (f := fun p ↦ d.factorization p)
      (Nat.mem_primeFactors.mpr ⟨P, H, by omega⟩);
  change g d ∣ d.factorization p at Z; intro E; rw [E, zero_dvd_iff] at Z;
  exact (P.factorization_pos_of_dvd (by omega) H).ne' Z

private noncomputable def divisorsEquiv {d : ℕ} (D : 1 < d) :
    (exponentMap ⁻¹' { d }) ≃ (g d).divisors := by
  let f (b : exponentMap ⁻¹' { d }) : (g d).divisors :=
    ⟨b.val.2 + 1,
      Nat.mem_divisors.mpr
        ⟨(powExists _ _ (by omega)).mpr ⟨b.val.1 + 2, b.prop⟩, nzG D⟩⟩
  apply Equiv.ofBijective f; constructor
  · rintro ⟨⟨i, j⟩, H⟩ ⟨⟨u, v⟩, L⟩ E; have J := congrArg Subtype.val E;
    change j + 1 = v + 1 at J; have T : j = v := by omega
    subst v; change (i + 2) ^ (j + 1) = d at H; change (u + 2) ^ (j + 1) = d at L;
    have := Nat.pow_left_injective (Nat.succ_ne_zero j) (H.trans L.symm); apply Subtype.ext;
    apply Prod.ext <;> simp_all
  · rintro ⟨k, K⟩; have P := Nat.pos_of_mem_divisors K;
    obtain ⟨n, H⟩ := (powExists _ _ (by omega)).mp (Nat.dvd_of_mem_divisors K);
    have N : 2 ≤ n := by
      by_contra! V;
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;>
          simp only [zero_pow P.ne', one_pow] at H <;>
        omega
    have A : (n - 2) + 2 = n := by omega
    have B : (k - 1) + 1 = k := by omega
    exact
      ⟨⟨(n - 2, k - 1), by change (n - 2 + 2) ^ (k - 1 + 1) = d; rw [A, B, H]⟩, Subtype.ext B⟩

private noncomputable abbrev muR (k : ℕ) : ℝ :=
  ArithmeticFunction.moebius k

private noncomputable abbrev entry (s : ℝ) (b : ℕ × ℕ) :=
  muR (b.2 + 1) * coeff (b.1 + 2) * wt s (exponentMap b)

private lemma sumFiber (s : ℝ) (d : ℕ) :
    (∑' b : exponentMap ⁻¹' { d }, entry s b.val) = (primitiveCoeff d : ℝ) * wt s d := by
  classical
  by_cases D : 1 < d
  · let e := divisorsEquiv D;
    have V (b : exponentMap ⁻¹' { d }) :
      entry s b.val = muR (e b).val * ((coeff d : ℝ) * wt s d) := by
      change
        muR (b.val.2 + 1) * coeff (b.val.1 + 2) * wt s (exponentMap b.val) =
          muR (b.val.2 + 1) * _;
      have B : exponentMap b.val = d := b.prop;
      have C : coeff (exponentMap b.val) = coeff (b.val.1 + 2) := coeffPow _ _ (by omega);
      rw [← C, B]; ring
    rw [tsum_congr V, e.tsum_eq (fun j ↦ muR j.val * ((coeff d : ℝ) * wt s d)), tsum_fintype,
      Finset.sum_coe_sort (g d).divisors (fun j ↦ muR j * ((coeff d : ℝ) * wt s d)), ←
      sum_mul];
    have Z :
      ∑ j ∈ (g d).divisors, ArithmeticFunction.moebius j = (1 : ArithmeticFunction ℤ) (g d) :=
      by rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius]
    rw [ArithmeticFunction.one_apply] at Z; have A := congrArg (fun n : ℤ ↦ (n : ℝ)) Z;
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at A;
    change (∑ j ∈ (g d).divisors, ((ArithmeticFunction.moebius j : ℤ) : ℝ)) * _ = _; rw [A];
    by_cases H : g d = 1 <;> simp [primitiveCoeff, D, H]
  · have : IsEmpty (exponentMap ⁻¹' { d }) :=
      ⟨fun b ↦
        D (b.prop ▸ Nat.one_lt_pow (Nat.succ_ne_zero b.val.2) (by omega : 1 < b.val.1 + 2))⟩;
    simp [primitiveCoeff, D]

private lemma multWt (s : ℝ) (d k : ℕ) :
    wt s (d ^ k) = wt s d ^ k ∧ wt s (d ^ k) = wt ((k : ℝ) * s) d := by
  unfold wt; push_cast; constructor
  · rw [← Real.rpow_natCast_mul (Nat.cast_nonneg d), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg d), Real.rpow_natCast]
  · rw [← Real.rpow_natCast_mul (Nat.cast_nonneg d), mul_neg]

private lemma inversion (s : ℝ) (S : 1 < s) :
    HasSum (fun j : ℕ ↦ muR (j + 1) * ((F (((j + 1 : ℕ) : ℝ) * s)).re - 1))
      (∑' d : ℕ, (primitiveCoeff d : ℝ) * wt s d) := by
  classical
  let a (i : ℕ) := (coeff (i + 2) : ℝ) * wt s (i + 2); let r := wt s 2;
  have R : 0 ≤ r := Real.rpow_nonneg (by norm_num) _;
  have L : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have A : Summable a := (summable_nat_add_iff 2).mpr (realSeries s S).summable
  have B : Summable (fun j : ℕ ↦ r ^ j) := (hasSum_geometric_of_lt_one R L).summable
  have Z : Summable (entry s) := by
    apply
      (A.mul_of_nonneg B
          (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (fun j ↦ pow_nonneg R j)).of_norm_bounded
    rintro ⟨i, j⟩; change ‖muR (j + 1) * coeff (i + 2) * wt s ((i + 2) ^ (j + 1))‖ ≤ _;
    rw [Real.norm_eq_abs, abs_mul, abs_mul, (multWt s _ _).1, pow_succ];
    let u := wt s (i + 2); have U : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _;
    have le : u ≤ r :=
      Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by change (2 : ℝ) ≤ (i + 2 : ℕ); push_cast; linarith) (by linarith)
    change
      |muR (j + 1)| * |(coeff (i + 2) : ℝ)| * |u ^ j * u| ≤ (coeff (i + 2) : ℝ) * u * r ^ j;
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (coeff (i + 2))),
      abs_of_nonneg (mul_nonneg (pow_nonneg U j) U)];
    have H : |muR (j + 1)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j + 1)
    calc
      _ ≤ 1 * (coeff (i + 2) : ℝ) * (r ^ j * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_right H (by positivity))
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ U le j) U) (by positivity)
          (by positivity)
      _ = _ := by ring
  have eqVal := (Z.hasSum.tsum_fiberwise exponentMap).congr_fun (fun d ↦ (sumFiber s d).symm);
  rw [eqVal.tsum_eq]; apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr Z.hasSum).prod_fiberwise;
  intro j; let k := j + 1; have K : 1 ≤ k := by omega
  have S' : 1 < (k : ℝ) * s := by
    have T : (1 : ℝ) ≤ k := by exact_mod_cast K
    nlinarith [mul_nonneg (sub_nonneg.mpr T) (by linarith : 0 ≤ s)]
  have H := (hasSum_nat_add_iff' 2).mpr (realSeries ((k : ℝ) * s) S');
  have small : (∑ d ∈ range 2, (coeff d : ℝ) * wt ((k : ℝ) * s) d) = 1 := by
    simp [Finset.sum_range_succ, coeff, allowed, wt]
  rw [small, Complex.ofReal_mul] at H; apply (H.mul_left (muR k)).congr_fun; intro i;
  change muR k * coeff (i + 2) * wt s ((i + 2) ^ k) = _; rw [(multWt s _ _).2]; ring

private lemma summablePrimitive (s : ℝ) (S : 1 < s) :
    Summable (fun d : ℕ ↦ (primitiveCoeff d : ℝ) * wt s d) := by
  apply (realSeries s S).summable.of_nonneg_of_le
  · intro d; exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro d; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _);
    exact_mod_cast
      (show primitiveCoeff d ≤ coeff d from by unfold primitiveCoeff; split_ifs <;> omega)

private lemma cutoff : (∑ d ∈ Icc 1 180, primitiveCoeff d) = 48 := by
  unfold primitiveCoeff coeff allowed g; decide +kernel

end GaussianCirclePowers
open GaussianCirclePowers
/-- **Power fibers of rational points on the unit circle.**

A rational unit-circle point has norm one and becomes a Gaussian integer on multiplication by
some positive integer. Its height is the least such integer. Its prime divisors are all one
modulo four. Height one consists of the four Gaussian units, and taking fourth powers
identifies two points exactly when they differ by such a unit. At height greater than one,
a class modulo units is not a proper power exactly when the prime exponents of the height
have greatest common divisor one.

For $k\ge1$, a positive height $d$ supports $k$-th powers precisely when its primes split
and all its prime exponents are multiples of $k$. There are then
$(4/\gcd(4,k))2^{\omega(d)}$ distinct powers, each with $\gcd(4,k)$ preimages. This
includes $d=1$, with the empty prime support.

Source: Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=25),
Theorem 8.3 and its factorization argument, pp. 25–27; prime classification, pp. 32–33.
The proper-power criterion and the power-map counts are derived here. -/
public theorem rational_unit_circle_power_fibers :
    let T (z : ℂ) :=
      Complex.normSq z = 1 ∧
        ∃ n : ℕ, 0 < n ∧ ∃ a : GaussianInt, (n : ℂ) * z = GaussianInt.toComplex a
    let H (z : ℂ) :=
      sInf {n : ℕ | 0 < n ∧ ∃ a : GaussianInt, (n : ℂ) * z = GaussianInt.toComplex a}
    let g (d : ℕ) := d.primeFactors.gcd (fun p ↦ d.factorization p)
    (∀ z : ℂ,
        T z →
          (∀ p ∈ (H z).primeFactors, p % 4 = 1) ∧
            (H z = 1 ↔ ∃ i : Fin 4, Complex.I ^ i.val = z)) ∧
      (∀ x y : ℂ, T x → T y → (x ^ 4 = y ^ 4 ↔ ∃ i : Fin 4, Complex.I ^ i.val * y = x)) ∧
        (∀ z : ℂ,
            T z →
              1 < H z →
                ((∀ k : ℕ, 1 < k → ¬∃ y : ℂ, T y ∧ (y ^ 4) ^ k = z ^ 4) ↔ g (H z) = 1)) ∧
          (∀ d k : ℕ,
              0 < d →
                0 < k →
                  Nat.card { z : ℂ // T z ∧ H z = d ∧ ∃ y : ℂ, T y ∧ y ^ k = z } =
                    if (∀ p ∈ d.primeFactors, p % 4 = 1) ∧ k ∣ g d then
                      (4 / Nat.gcd 4 k) * 2 ^ d.primeFactors.card
                    else 0) ∧
            ∀ k : ℕ,
              0 < k →
                ∀ z : ℂ,
                  (∃ y : ℂ, T y ∧ y ^ k = z) →
                    Nat.card { y : ℂ // T y ∧ y ^ k = z } = Nat.gcd 4 k := by
  classical
  intro T H g; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z Z;
    exact ⟨(validAt Z).2, ⟨fun h ↦ (torGroup z).mp ⟨Z, h⟩, fun h ↦ ((torGroup z).mpr h).2⟩⟩
  · intro x y X Y; constructor
    · intro E; obtain ⟨i, V, _⟩ := torCancel X Y (by decide : 0 < 4) E; exact ⟨i, V⟩
    · rintro ⟨i, rfl⟩; rw [mul_pow, show (Complex.I ^ i.val) ^ 4 = 1 from torFour i, one_mul]
  · intro z Z D; exact primIff D ⟨z ^ 4, ⟨z, Z, rfl⟩, rfl⟩
  · intro d k D K; have E := imgResult d k D K;
    have pred (z : ℂ) :
      (T z ∧ H z = d ∧ ∃ y : ℂ, T y ∧ y ^ k = z) ↔
        point z ∧ ht z = d ∧ Nonempty (roots z k) :=
      by simp only [roots, nonempty_subtype]; rfl
    have criterion :
      (allowed d ∧ k ∣ GaussianCirclePowers.g d) ↔
        ((∀ p ∈ d.primeFactors, p % 4 = 1) ∧ k ∣ g d) :=
      ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨D.ne', h.1⟩, h.2⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight pred), E]
    by_cases h : (∀ p ∈ d.primeFactors, p % 4 = 1) ∧ k ∣ g d
    · rw [ite_eq_left (criterion.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun v ↦ h (criterion.mp v)), ite_eq_right h]
  · rintro k K z ⟨y, Y, E⟩; exact fiberCard K (y := z) ⟨y, Y, E⟩

/-- **The Dirichlet series of power-primitive unit-circle directions.**

Group rational unit-circle points of a given least denominator $d$ modulo the four Gaussian
units, encoding each class by its common fourth power. The series of all classes is
$F(s)=\zeta(s)L(s,\chi_{-4})/((1+2^{-s})\zeta(2s))$. For real $s>1$, the series counting
classes that are not proper powers, with the torsion class removed, is
$\sum_{k\ge1}\mu(k)(F(ks)-1)$. The subtraction removes height one before inversion. There
are $48$ non-torsion power-primitive classes of height at most $180$.

Source: Keith Conrad, [*The Gaussian Integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf#page=25),
Theorem 8.3, pp. 25–27, and prime classification, pp. 32–33. The height series, its Möbius
inversion and the finite count are derived here. -/
public theorem power_primitive_circle_height_series :
    let T (z : ℂ) :=
      Complex.normSq z = 1 ∧
        ∃ n : ℕ, 0 < n ∧ ∃ a : GaussianInt, (n : ℂ) * z = GaussianInt.toComplex a
    let H (z : ℂ) :=
      sInf {n : ℕ | 0 < n ∧ ∃ a : GaussianInt, (n : ℂ) * z = GaussianInt.toComplex a}
    let C (d : ℕ) := { y : ℂ // ∃ z : { z : ℂ // T z ∧ H z = d }, z.val ^ 4 = y }
    let P (d : ℕ) :=
      Nat.card { y : C d // 1 < d ∧ ∀ k : ℕ, 1 < k → ¬∃ x : ℂ, T x ∧ (x ^ 4) ^ k = y.val }
    let χ := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    let F (s : ℂ) :=
      riemannZeta s * LSeries (fun n : ℕ ↦ χ n) s /
        ((1 + (2 : ℂ) ^ (-s)) * riemannZeta (2 * s))
    (∀ s : ℝ,
        1 < s →
          LSeriesHasSum (fun d ↦ (Nat.card (C d) : ℂ)) s (F s) ∧
            Summable (fun d : ℕ ↦ (P d : ℝ) * (d : ℝ) ^ (-s)) ∧
              HasSum
                (fun j : ℕ ↦
                  (ArithmeticFunction.moebius (j + 1) : ℝ) *
                    ((F (((j + 1 : ℕ) : ℂ) * (s : ℂ))).re - 1))
                (∑' d : ℕ, (P d : ℝ) * (d : ℝ) ^ (-s))) ∧
      (∑ d ∈ Finset.Icc 1 180, P d) = 48 := by
  intro T H C P χ F; have pc (d : ℕ) : P d = primitiveCoeff d := primitiveCard d;
  have cc (d : ℕ) : Nat.card (C d) = coeff d := dirCard d
  constructor
  · intro s S; simp only [pc, cc]; exact ⟨zSeries s S, summablePrimitive s S, inversion s S⟩
  · simp only [pc]; exact cutoff

end MetaMathlibExt
