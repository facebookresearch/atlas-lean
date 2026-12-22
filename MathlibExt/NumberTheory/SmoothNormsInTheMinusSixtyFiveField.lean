/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

/-! # Smooth norms in the quadratic field of discriminant minus 260 -/

namespace MetaMathlibExt
namespace SmoothMinusSixtyFive
open NumberField Ideal
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (s : 𝓞 K) (b : Module.Basis (Fin 2) ℤ (𝓞 K))
  (B : ∀ i, b i = ![1, s] i) (S : s * s = -65)
private abbrev elt (x y : ℤ) :=
  (x : 𝓞 K) + y * s

omit [NumberField K] in
include B in
private lemma rep (x y : ℤ) : b.repr (elt s x y) 0 = x ∧ b.repr (elt s x y) 1 = y := by
  have E : elt s x y = x • b 0 + y • b 1 := by rw [B, B]; simp [elt, zsmul_eq_mul]
  rw [E];
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply];
  simp

omit [NumberField K] in
include B in
private lemma coord (z : 𝓞 K) : elt s (b.repr z 0) (b.repr z 1) = z := by
  conv_rhs => rw [← b.sum_repr z, Fin.sum_univ_two, B, B]
  simp [elt, zsmul_eq_mul]

omit [NumberField K] in
include S in
private lemma prod (x y u v : ℤ) :
    elt s x y * elt s u v = elt s (x * u - 65 * y * v) (x * v + y * u) := by
  simp only [elt, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add];
  linear_combination (y : 𝓞 K) * (v : 𝓞 K) * S

omit [NumberField K] in
include B S in
private lemma norm (x y : ℤ) : Algebra.norm ℤ (elt s x y) = x ^ 2 + 65 * y ^ 2 := by
  have E : Algebra.leftMulMatrix b (elt s x y) = !![x, -65 * y; y, x] := by
    apply Matrix.ext; intro i j; rw [Algebra.leftMulMatrix_eq_repr_mul]; fin_cases j
    · change b.repr (elt s x y * b 0) i = _; rw [show b 0 = 1 from B 0, mul_one]; fin_cases i;
      · exact (rep s b B x y).1
      · exact (rep s b B x y).2
    · change b.repr (elt s x y * b 1) i = _;
      rw [show b 1 = elt s 0 1 by rw [B]; simp [elt], prod s S];
      simp only [mul_zero, mul_one, zero_sub, add_zero]; fin_cases i;
      · simpa using (rep s b B (-(65 * y)) x).1
      · exact (rep s b B _ _).2
  rw [Algebra.norm_eq_matrix_det b, E, Matrix.det_fin_two]; change x * x - (-65 * y) * y = _;
  ring

include B S in
private def eval (p : ℕ) (r : ℤ) (H : (r : ZMod p) ^ 2 = -65) : 𝓞 K →+* ZMod p
    where
  toFun z := (b.repr z 0 : ZMod p) + (b.repr z 1 : ZMod p) * r
  map_zero' := by simp
  map_one' := by
    have E := rep s b B 1 0
    simp only [elt, Int.cast_one, Int.cast_zero, zero_mul, add_zero] at E
    rw [E.1, E.2]; simp
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro z w; generalize ha : b.repr z 0 = a; generalize hc : b.repr z 1 = c;
    generalize hd : b.repr w 0 = d; generalize he : b.repr w 1 = e
    have Z : z = elt s a c := by rw [← ha, ← hc, coord s b B]
    have W : w = elt s d e := by rw [← hd, ← he, coord s b B]
    rw [Z, W, prod s S, (rep s b B _ _).1, (rep s b B _ _).2]; push_cast;
    linear_combination -((c : ZMod p) * e) * H

private abbrev idl (p : ℕ) (r : ℤ) :=
  Ideal.span ({(p : 𝓞 K), s - r} : Set (𝓞 K))

include B S in
private lemma quotient (p : ℕ) [NeZero p] (r : ℤ) (H : (r : ZMod p) ^ 2 = -65) :
    Ideal.absNorm (idl s p r) = p ∧
      ∀ x y : ℤ, elt s x y ∈ idl s p r ↔ ((x : ZMod p) + y * r = 0) := by
  let f := eval s b B S p r H
  have E (x y : ℤ) : f (elt s x y) = (x : ZMod p) + y * r := by
    change ((_ : ℤ) : ZMod p) + _ * _ = _; rw [(rep s b B _ _).1, (rep s b B _ _).2]
  have h : idl s p r = RingHom.ker f := by
    apply le_antisymm
    · apply span_le.mpr; rintro z (rfl | j)
      · change f _ = 0; rw [map_natCast, ZMod.natCast_self]
      · obtain rfl := Set.mem_singleton_iff.mp j; change f (s - r) = 0;
        rw [show s - (r : 𝓞 K) = elt s (-r) 1 by simp [elt]; ring, E]; push_cast; ring
    · intro z Z; let x := b.repr z 0; let y := b.repr z 1;
      have Y : elt s x y = z := coord s b B z; change f z = 0 at Z; rw [← Y, E] at Z
      have D : (p : ℤ) ∣ x + y * r :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact Z);
      obtain ⟨c, C⟩ := D
      have V : z = (c : 𝓞 K) * p + y * (s - r) := by
        rw [← Y]; dsimp only [elt];
        have T := congrArg (Int.castRingHom (𝓞 K)) C;
        simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_natCast] at T;
        linear_combination T
      rw [V];
      exact
        (idl s p r).add_mem ((idl s p r).mul_mem_left _ (subset_span (by simp)))
          ((idl s p r).mul_mem_left _ (subset_span (by simp)))
  have F : Function.Surjective f := by
    intro x; use (x.val : 𝓞 K);
    rw [map_natCast, ZMod.natCast_zmod_val]
  refine ⟨?_, ?_⟩
  · rw [h, Ideal.absNorm_apply];
    exact
      (Nat.card_congr (RingHom.quotientKerEquivOfSurjective F).toEquiv).trans
        (by rw [Nat.card_eq_fintype_card, ZMod.card])
  · intro x y; rw [h]; exact (congrArg (· = 0) (E x y)).to_iff

private abbrev A :=
  idl s 2 1

private abbrev P :=
  idl s 3 (-1)

private abbrev Q :=
  idl s 3 1

private abbrev V :=
  idl s 5 0

private lemma equalOfNorm {I J : Ideal (𝓞 K)} (H : I ≤ J)
    (N : Ideal.absNorm I = Ideal.absNorm J) (M : Ideal.absNorm J ≠ 0) : I = J := by
  obtain ⟨D, E⟩ := Ideal.dvd_iff_le.mpr H; rw [E, map_mul] at N;
  have U : Ideal.absNorm D = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero M) (by simpa using N);
  rw [Ideal.absNorm_eq_one_iff.mp U, mul_top] at E; exact E

include B S in
private lemma facts :
    Ideal.absNorm (A s) = 2 ∧
      Ideal.absNorm (P s) = 3 ∧
        Ideal.absNorm (Q s) = 3 ∧
          Ideal.absNorm (V s) = 5 ∧
            P s ≠ Q s ∧
              A s ^ 2 = Ideal.span { 2 } ∧
                P s * Q s = Ideal.span { 3 } ∧ V s ^ 2 = Ideal.span { 5 } := by
  have a := quotient s b B S 2 1 (by decide); have p := quotient s b B S 3 (-1) (by decide);
  have q := quotient s b B S 3 1 (by decide); have v := quotient s b B S 5 0 (by decide)
  have d : Module.finrank ℤ (𝓞 K) = 2 := by rw [Module.finrank_eq_card_basis b]; rfl
  have NN (n : ℕ) : Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ 2 := by
    rw [Ideal.absNorm_span_natCast, d]
  have mul (n : ℕ) (r t : ℤ) (T : (n : 𝓞 K) ∣ (s - r) * (s - t)) :
    idl s n r * idl s n t ≤ Ideal.span {(n : 𝓞 K)} := by
    rw [idl, idl, span_mul_span, span_le]; rintro w ⟨x, X, y, Y, rfl⟩;
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at X Y;
    rcases X with X | X <;> rcases Y with Y | Y <;> rw [X, Y] <;>
        apply mem_span_singleton.mpr <;>
      first
      | exact T
      | exact dvd_mul_left ..
      | exact dvd_mul_right ..
  refine ⟨a.1, p.1, q.1, v.1, ?_, ?_, ?_, ?_⟩
  · intro E; have L := (p.2 1 1).mpr (by decide); change elt s 1 1 ∈ P s at L; rw [E] at L;
    exact (by decide : ¬((1 : ZMod 3) + 1 * 1 = 0)) ((q.2 1 1).mp L)
  · rw [pow_two];
    apply
      equalOfNorm (mul 2 1 1 ⟨-32 - s, by push_cast; linear_combination S⟩)
        (by rw [map_mul, a.1, NN 2]; decide);
    rw [NN 2]; decide
  · apply
      equalOfNorm (mul 3 (-1) 1 ⟨-22, by push_cast; linear_combination S⟩)
        (by rw [map_mul, p.1, q.1, NN 3]; decide);
    rw [NN 3]; decide
  · rw [pow_two];
    apply
      equalOfNorm (mul 5 0 0 ⟨-13, by push_cast; linear_combination S⟩)
        (by rw [map_mul, v.1, NN 5]; decide);
    rw [NN 5]; decide

open UniqueFactorizationMonoid in
private noncomputable def ord (L I : Ideal (𝓞 K)) : ℕ := by
  classical exact (normalizedFactors I).count L

open UniqueFactorizationMonoid in
open Classical in
private lemma ordWord {L W X Y Z : Ideal (𝓞 K)} (w : Prime W) (x : Prime X) (y : Prime Y)
    (z : Prime Z) (a i j c : ℕ) :
    ord L (W ^ a * X ^ i * Y ^ j * Z ^ c) =
      (if L = W then a else 0) + (if L = X then i else 0) + (if L = Y then j else 0) +
        (if L = Z then c else 0) := by
  classical
  have w0 := pow_ne_zero a w.ne_zero; have x0 := pow_ne_zero i x.ne_zero;
  have y0 := pow_ne_zero j y.ne_zero; have z0 := pow_ne_zero c z.ne_zero
  simp only [ord, normalizedFactors_mul (mul_ne_zero (mul_ne_zero w0 x0) y0) z0,
    normalizedFactors_mul (mul_ne_zero w0 x0) y0, normalizedFactors_mul w0 x0,
    normalizedFactors_pow, normalizedFactors_irreducible w.irreducible,
    normalizedFactors_irreducible x.irreducible, normalizedFactors_irreducible y.irreducible,
    normalizedFactors_irreducible z.irreducible, normalize_eq, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_singleton];
  split_ifs <;> simp_all

private abbrev word (a i j c : ℕ) :=
  A s ^ a * P s ^ i * Q s ^ j * V s ^ c

private abbrev num (a b c : ℕ) :=
  2 ^ a * 3 ^ b * 5 ^ c

private lemma numInj {a b c d e f : ℕ} (E : num a b c = num d e f) : a = d ∧ b = e ∧ c = f := by
  have val (p : ℕ) := congrArg (fun n : ℕ ↦ n.factorization p) E
  have A := val 2; have B := val 3; have C := val 5;
  simp only [num, ne_eq, mul_eq_zero, Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and, or_self,
    not_false_eq_true, Nat.factorization_mul, Nat.factorization_pow,
    Nat.prime_two.factorization, Finsupp.smul_single, smul_eq_mul, mul_one,
    Nat.prime_three.factorization, (by decide : Nat.Prime 5).factorization, Finsupp.coe_add,
    Pi.add_apply, Finsupp.single_eq_same, Nat.reduceEqDiff, Finsupp.single_eq_of_ne, add_zero,
    Nat.succ_ne_self, zero_add] at A B C;
  exact ⟨A, B, C⟩

private lemma primes {I : Ideal (𝓞 K)} {p : ℕ} (H : Ideal.absNorm I = p) (P : p.Prime) :
    Prime I :=
  (Ideal.irreducible_of_irreducible_absNorm (H ▸ (Nat.prime_iff.mp P).irreducible)).prime

include B S in
private lemma valuation (a i j c : ℕ) :
    ord (A s) (word s a i j c) = a ∧
      ord (P s) (word s a i j c) = i ∧
        ord (Q s) (word s a i j c) = j ∧ ord (V s) (word s a i j c) = c := by
  classical
  obtain ⟨A, P, Q, V, D, _⟩ := facts s b B S
  have n {I J : Ideal (𝓞 K)} {p q : ℕ} (A : Ideal.absNorm I = p) (B : Ideal.absNorm J = q)
    (h : p ≠ q) : I ≠ J := fun E ↦ h (A.symm.trans ((congrArg Ideal.absNorm E).trans B))
  have AP := n A P (by decide); have AQ := n A Q (by decide); have AV := n A V (by decide);
  have PV := n P V (by decide); have QV := n Q V (by decide)
  simp [word,
    ordWord (primes A Nat.prime_two) (primes P Nat.prime_three) (primes Q Nat.prime_three)
        (primes V (by decide)),
    AP, AQ, AV, PV, QV, D, Ne.symm]

include B S in
private lemma wordNorm (a i j c : ℕ) : Ideal.absNorm (word s a i j c) = num a (i + j) c := by
  obtain ⟨A, P, Q, V, _⟩ := facts s b B S;
  simp [word, num, map_mul, map_pow, A, P, Q, V, pow_add, mul_assoc]

include B S in
private lemma factors (a e c : ℕ) (I : Ideal (𝓞 K)) (E : Ideal.absNorm I = num a e c) :
    ∃ i ≤ e, I = word s a i (e - i) c := by
  obtain ⟨NA, NP, NQ, NV, _, A₂, PQ, V₂⟩ := facts s b B S
  have d : I ∣ Ideal.span {((num a e c : ℕ) : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (by rintro _ ⟨⟩; rw [← E]; exact I.absNorm_mem))
  simp only [num, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← A₂, ← PQ, ← V₂,
    mul_pow, ← pow_mul] at d
  have DD : I ∣ word s (2 * a) e e (2 * c) := by simpa only [word, mul_assoc] using d
  obtain ⟨W, Z, W₁, Z₁, U⟩ := exists_dvd_and_dvd_of_dvd_mul DD;
  obtain ⟨T, Y, T₁, Y₁, F⟩ := exists_dvd_and_dvd_of_dvd_mul W₁;
  obtain ⟨U₁, X, U₂, X₁, G⟩ := exists_dvd_and_dvd_of_dvd_mul T₁
  obtain ⟨d, _, D⟩ := (dvd_prime_pow (primes NA Nat.prime_two) _).mp U₂;
  obtain ⟨i, hi, J⟩ := (dvd_prime_pow (primes NP Nat.prime_three) _).mp X₁;
  obtain ⟨j, _, L⟩ := (dvd_prime_pow (primes NQ Nat.prime_three) _).mp Y₁;
  obtain ⟨f, _, M⟩ := (dvd_prime_pow (primes NV (by decide)) _).mp Z₁
  have H : I = word s d i j f := by
    rw [U, F, G, associated_iff_eq.mp D, associated_iff_eq.mp J, associated_iff_eq.mp L,
      associated_iff_eq.mp M]
  obtain ⟨rfl, H₂, rfl⟩ :=
    numInj ((wordNorm s b B S d i j f).symm.trans ((congrArg Ideal.absNorm H.symm).trans E));
  use i, hi; convert H using 3; omega

include B S in
private lemma powers :
    Ideal.span {elt s 4 1} = P s ^ 4 ∧ Ideal.span {elt s 5 1} = A s * Q s ^ 2 * V s := by
  have H (a : ℤ) : Ideal.absNorm (Ideal.span {elt s a 1}) = (a ^ 2 + 65 * 1 ^ 2).natAbs := by
    rw [Ideal.absNorm_span_singleton, norm s b B S]
  obtain ⟨i, L, E⟩ :=
    factors s b B S 0 4 0 _
      (show Ideal.absNorm (Ideal.span {elt s 4 1}) = num 0 4 0 by rw [H]; decide)
  obtain ⟨j, M, F⟩ :=
    factors s b B S 1 2 1 _
      (show Ideal.absNorm (Ideal.span {elt s 5 1}) = num 1 2 1 by rw [H]; decide)
  have noQ : ¬Q s ∣ Ideal.span {elt s 4 1} := by
    intro D;
    have G := Ideal.dvd_iff_le.mp D (Ideal.subset_span (Set.mem_singleton _));
    exact
      (by decide : ¬((4 : ZMod 3) + 1 * 1 = 0))
        ((quotient s b B S 3 1 (by decide)).2 _ _ |>.mp G)
  have noP : ¬P s ∣ Ideal.span {elt s 5 1} := by
    intro D;
    have G := Ideal.dvd_iff_le.mp D (Ideal.subset_span (Set.mem_singleton _));
    exact
      (by decide : ¬((5 : ZMod 3) + 1 * (-1) = 0))
        ((quotient s b B S 3 (-1) (by decide)).2 _ _ |>.mp G)
  have J (I : Ideal (𝓞 K)) (a : ℕ) (h : 0 < a) : I ∣ I ^ a := dvd_pow_self _ h.ne'
  have Y : i = 4 := by
    by_contra N; apply noQ; rw [E];
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (J _ (4 - i) (by omega)) _) _
  have X : j = 0 := by
    by_contra N; apply noP; rw [F];
    exact
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (J _ j (by omega)) _) _)
        _
  simpa [word, Y, X] using And.intro E F

open Classical in
private noncomputable def cls (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if h : I = 0 then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩

private lemma clmul {I J : Ideal (𝓞 K)} (h : I ≠ 0) (k : J ≠ 0) :
    cls (I * J) = cls I * cls J := by
  classical simp only [cls, dite_eq_right h, dite_eq_right k, dite_eq_right (mul_ne_zero h k)];
  exact
    map_mul (ClassGroup.mk0 (R := 𝓞 K))
      (⟨I, mem_nonZeroDivisors_of_ne_zero h⟩ : (Ideal (𝓞 K))⁰)
      ⟨J, mem_nonZeroDivisors_of_ne_zero k⟩

private lemma clpow {I : Ideal (𝓞 K)} (h : I ≠ 0) (n : ℕ) : cls (I ^ n) = cls I ^ n := by
  classical simp only [cls, dite_eq_right h, dite_eq_right (pow_ne_zero n h)];
  exact map_pow ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero h⟩ n

private lemma clprincipal (I : Ideal (𝓞 K)) : cls I = 1 ↔ I.IsPrincipal := by
  classical
  by_cases h : I = 0
  · subst I; simp only [cls, dite_eq_left, true_iff, Submodule.zero_eq_bot]; infer_instance
  · simp only [cls, dite_eq_right h]; exact ClassGroup.mk0_eq_one_iff _

private lemma clspan (x : 𝓞 K) : cls (Ideal.span { x }) = 1 :=
  (clprincipal _).mpr ⟨x, rfl⟩

include B S in
private lemma smallGen {I : Ideal (𝓞 K)} (H : I.IsPrincipal) (N : Ideal.absNorm I < 65) :
    ∃ x : ℤ, I = Ideal.span {(x : 𝓞 K)} ∧ (Ideal.absNorm I : ℤ) = x ^ 2 := by
  obtain ⟨z, Z⟩ := H; change I = Ideal.span { z } at Z; let x := b.repr z 0;
  let y := b.repr z 1
  have E : elt s x y = z := coord s b B z;
  have Q : (Ideal.absNorm I : ℤ) = x ^ 2 + 65 * y ^ 2 := by
    rw [Z, Ideal.absNorm_span_singleton, ← E, norm s b B S, Int.natCast_natAbs,
      abs_of_nonneg (by positivity)]
  have Y : y = 0 := by
    by_contra h; have H : (Ideal.absNorm I : ℤ) < 65 := by exact_mod_cast N
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
  use x; rw [← E, Y] at Z; rw [Y] at Q; simpa [elt] using And.intro Z Q

include B S in
private lemma classes :
    (cls (A s)) ^ 2 = 1 ∧
      (cls (P s)) ^ 4 = 1 ∧
        cls (Q s) = (cls (P s))⁻¹ ∧
          cls (V s) = cls (A s) * cls (P s) ^ 2 ∧
            cls (A s) ≠ 1 ∧ cls (P s) ^ 2 ≠ 1 ∧ cls (A s) * cls (P s) ^ 2 ≠ 1 := by
  obtain ⟨NA, NP, NQ, NV, D, H₂, H₃, _⟩ := facts s b B S; obtain ⟨FP, FV⟩ := powers s b B S
  have nz {I : Ideal (𝓞 K)} {n : ℕ} (H : Ideal.absNorm I = n) (N : n ≠ 0) : I ≠ 0 := by
    rintro rfl; exact N (H.symm.trans (map_zero _))
  have a := nz NA (by decide); have p := nz NP (by decide); have q := nz NQ (by decide);
  have v := nz NV (by decide)
  have AA : cls (A s) ^ 2 = 1 := by rw [← clpow a, H₂, clspan]
  have GG : cls (P s) ^ 4 = 1 := by rw [← clpow p, ← FP, clspan]
  have pq : cls (P s) * cls (Q s) = 1 := by rw [← clmul p q, H₃, clspan]
  have QQ : cls (Q s) = (cls (P s))⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr;
    simpa [mul_comm] using pq
  have hv := congrArg cls FV;
  rw [clspan, clmul (mul_ne_zero a (pow_ne_zero _ q)) v, clmul a (pow_ne_zero _ q), clpow q,
    QQ] at hv
  have V : cls (V s) = cls (A s) * cls (P s) ^ 2 := by
    calc
      _ = (cls (A s) ^ 2) * ((cls (P s))⁻¹ ^ 2 * cls (P s) ^ 2) * cls (V s) := by simp [AA]
      _ = cls (A s) * cls (P s) ^ 2 * (cls (A s) * (cls (P s))⁻¹ ^ 2 * cls (V s)) := by
        simp only [pow_two]; ac_rfl
      _ = _ := by rw [← hv, mul_one]
  have nol {I : Ideal (𝓞 K)} (h : Ideal.absNorm I = 2 ∨ Ideal.absNorm I = 18) :
    ¬I.IsPrincipal := by
    intro H; obtain ⟨x, _, X⟩ := smallGen s b B S H (by omega);
    rcases h with h | h <;> rw [h] at X <;> norm_num at X <;>
      have hx : -5 ≤ x ∧ x ≤ 5 := by constructor <;> nlinarith
    all_goals obtain ⟨L, R⟩ := hx; interval_cases x <;> norm_num at X
  refine ⟨AA, GG, QQ, V, fun H ↦ nol (Or.inl NA) ((clprincipal _).mp H), ?_, ?_⟩
  · intro H; rw [← clpow p, clprincipal] at H;
    have N : Ideal.absNorm (P s ^ 2) = 9 := by rw [map_pow, NP]; decide
    obtain ⟨x, E, X⟩ := smallGen s b B S H (by omega); rw [N] at X; norm_num at X;
    have h : x = 3 ∨ x = -3 := by
      have : (x - 3) * (x + 3) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with H | H <;> omega
    have W : P s ^ 2 = P s * Q s := by rw [H₃, E]; rcases h with rfl | rfl <;> simp
    rw [pow_two] at W; exact D (mul_left_cancel₀ p W)
  · intro H; rw [← clpow p, ← clmul a (pow_ne_zero _ p), clprincipal] at H;
    apply nol (I := A s * P s ^ 2) _ H; right; rw [map_mul, map_pow, NA, NP]; decide

private lemma independent {G : Type*} [CommGroup G] (A P : G) (AA : A ^ 2 = 1)
    (PP : P ^ 4 = 1) (a : A ≠ 1) (p : P ^ 2 ≠ 1) (ap : A * P ^ 2 ≠ 1) (x y : ℤ) :
    A ^ x * P ^ y = 1 ↔ 2 ∣ x ∧ 4 ∣ y := by
  have red (g : G) (n : ℕ) (N : g ^ n = 1) (i : ℤ) : g ^ i = g ^ (i % n) := by
    conv_lhs =>
      rw [← Int.emod_add_mul_ediv i n, zpow_add, zpow_mul, zpow_natCast, N, one_zpow, mul_one]
  rw [red A 2 AA x, red P 4 PP y]; let i := x % 2; let j := y % 4;
  have I : i = 0 ∨ i = 1 := by dsimp [i]; omega
  have J : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by dsimp [j]; omega
  have non (i j : ℤ) (h : A ^ i * P ^ j = 1) : (4 : ℤ) ∣ 2 * j := by
    have H : P ^ (2 * j) = 1 := by
      calc
        _ = (A ^ i * P ^ j) ^ 2 / (A ^ 2) ^ i := by
          rw [mul_pow, ← zpow_natCast (A ^ i), ← zpow_mul, ← zpow_natCast A 2, ← zpow_mul,
            mul_comm i, ← zpow_natCast (P ^ j), ← zpow_mul, mul_comm j];
          simp [mul_comm]
        _ = _ := by simp [h, AA]
    have ord : orderOf P = 4 := by
      have D := orderOf_dvd_of_pow_eq_one PP
      have alt : ∀ n : ℕ, n ∣ 4 → n = 1 ∨ n = 2 ∨ n = 4 := by
        intro n T;
        have := Nat.le_of_dvd (by decide : 0 < 4) T; interval_cases n <;> norm_num at *
      rcases alt _ D with L | L | L
      · have X := pow_orderOf_eq_one P; rw [L, pow_one] at X;
        exact False.elim (p (by simp [X]))
      · exact False.elim (p (L ▸ pow_orderOf_eq_one P))
      · exact L
    have D := orderOf_dvd_iff_zpow_eq_one.mpr H; simpa [ord] using D
  change A ^ i * P ^ j = 1 ↔ _; constructor
  · intro H; have D := non i j H;
    rcases I with I | I <;> rcases J with J | J | J | J <;> rw [I, J] at H <;> rw [J] at D <;>
        norm_num at H D <;>
      first
      | contradiction
      | dsimp [i, j] at I J; omega
  · rintro ⟨X, Y⟩; simp [i, j, Int.emod_eq_zero_of_dvd X, Int.emod_eq_zero_of_dvd Y]

private lemma regroup {G : Type*} [CommGroup G] (A P : G) (a i j c : ℕ) :
    A ^ a * P ^ i * P⁻¹ ^ j * (A * P ^ 2) ^ c =
      A ^ ((a : ℤ) + c) * P ^ ((i : ℤ) - j + 2 * c) :=
  by
  rw [zpow_add A, zpow_add P, zpow_sub, zpow_mul, mul_pow];
  simp only [zpow_natCast, zpow_ofNat, inv_pow];
  simp only [mul_left_comm, mul_assoc]

set_option maxHeartbeats 1500000 in
-- Normalize the products of powers in the integral ideal class group.
include B S in
private lemma label (a i j c : ℕ) (u v : ℤ) :
    cls (word s a i j c) = cls (A s) ^ u * cls (P s) ^ v ↔
      ((a : ℤ) + c) ≡ u [ZMOD 2] ∧ ((i : ℤ) - j + 2 * c) ≡ v [ZMOD 4] := by
  obtain ⟨NA, NP, NQ, NV, _⟩ := facts s b B S;
  obtain ⟨AA, PP, Q, V, X, Y, Z⟩ := classes s b B S
  have nz {I : Ideal (𝓞 K)} {n : ℕ} (H : Ideal.absNorm I = n) (N : n ≠ 0) : I ≠ 0 := by
    rintro rfl; exact N (H.symm.trans (map_zero _))
  have F :
    cls (word s a i j c) = cls (A s) ^ ((a : ℤ) + c) * cls (P s) ^ ((i : ℤ) - j + 2 * c) := by
    unfold word;
    rw [clmul
        (mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ (nz NA (by decide)))
            (pow_ne_zero _ (nz NP (by decide))))
          (pow_ne_zero _ (nz NQ (by decide))))
        (pow_ne_zero _ (nz NV (by decide))),
      clmul
        (mul_ne_zero (pow_ne_zero _ (nz NA (by decide))) (pow_ne_zero _ (nz NP (by decide))))
        (pow_ne_zero _ (nz NQ (by decide))),
      clmul (pow_ne_zero _ (nz NA (by decide))) (pow_ne_zero _ (nz NP (by decide))),
      clpow (nz NA (by decide)), clpow (nz NP (by decide)), clpow (nz NQ (by decide)),
      clpow (nz NV (by decide)), Q, V];
    exact regroup _ _ _ _ _ _
  rw [F];
  have J :
    cls (A s) ^ ((a : ℤ) + c) * cls (P s) ^ ((i : ℤ) - j + 2 * c) =
        cls (A s) ^ u * cls (P s) ^ v ↔
      cls (A s) ^ ((a : ℤ) + c - u) * cls (P s) ^ ((i : ℤ) - j + 2 * c - v) = 1 :=
    by
    rw [← mul_inv_eq_one];
    simp only [zpow_sub, mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [J, independent _ _ AA PP X Y Z, Int.modEq_iff_dvd, Int.modEq_iff_dvd]; omega

private abbrev gen {R : Type*} [CommRing R] (x : R) :=
  Ideal.span { x }

private def primitive (I : Ideal (𝓞 K)) :=
  ∀ p : ℕ, p.Prime → ¬gen (p : 𝓞 K) ∣ I

include B in
private lemma primPair (x y : ℤ) : primitive (gen (elt s x y)) ↔ x.gcd y = 1 := by
  have L (p : ℕ) : gen (p : 𝓞 K) ∣ gen (elt s x y) ↔ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]; constructor
    · rintro ⟨w, W⟩; have H : elt s x y = (p : ℤ) • w := by simpa [zsmul_eq_mul] using W
      have C (i : Fin 2) := congrArg (fun v ↦ b.repr v i) H
      have U := C 0; have V := C 1; rw [(rep s b B x y).1] at U; rw [(rep s b B x y).2] at V;
      exact
        ⟨⟨_, by simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using U⟩,
          ⟨_, by simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using V⟩⟩
    · rintro ⟨⟨a, rfl⟩, ⟨d, rfl⟩⟩; use elt s a d; simp [elt]; ring
  constructor
  · intro H; by_contra N; obtain ⟨p, P, D⟩ := Nat.exists_prime_and_dvd N;
    have T := Int.natCast_dvd_natCast.mpr D;
    exact H p P ((L p).mpr ⟨T.trans (Int.gcd_dvd_left ..), T.trans (Int.gcd_dvd_right ..)⟩)
  · intro H p P D; obtain ⟨a, b⟩ := (L p).mp D; have J := Int.dvd_gcd a b; rw [H] at J;
    exact P.not_dvd_one J

omit [NumberField K] in
private lemma wordAdd (a i j c d k l f : ℕ) :
    word s (a + d) (i + k) (j + l) (c + f) = word s a i j c * word s d k l f := by
  simp only [word, pow_add]; ac_rfl

open UniqueFactorizationMonoid in
private lemma ordLe {I J : Ideal (𝓞 K)} (M : J ≠ 0) (D : I ∣ J) (L : Ideal (𝓞 K)) :
    ord L I ≤ ord L J := by
  classical obtain ⟨W, rfl⟩ := D; rw [mul_ne_zero_iff] at M;
  simp only [ord, normalizedFactors_mul M.1 M.2, Multiset.count_add]; omega

include B S in
private lemma primWord (a i j c : ℕ) :
    primitive (word s a i j c) ↔ a ≤ 1 ∧ c ≤ 1 ∧ (i = 0 ∨ j = 0) := by
  obtain ⟨_, _, _, _, _, A2, PQ, V2⟩ := facts s b B S
  have W (a i j c d k l f : ℕ) (H : a ≤ d) (I : i ≤ k) (J : j ≤ l) (C : c ≤ f) :
    word s a i j c ∣ word s d k l f :=
    ⟨word s (d - a) (k - i) (l - j) (f - c), by
      rw [← wordAdd];
      simp [Nat.add_sub_of_le H, Nat.add_sub_of_le I, Nat.add_sub_of_le J,
        Nat.add_sub_of_le C]⟩
  have T : gen (2 : 𝓞 K) = word s 2 0 0 0 := by simp [word, gen, A2]
  have G : gen (3 : 𝓞 K) = word s 0 1 1 0 := by simp [word, gen, PQ]
  have F : gen (5 : 𝓞 K) = word s 0 0 0 2 := by simp [word, gen, V2]
  constructor
  · intro h; have t := h 2 (by decide); have g := h 3 (by decide); have f := h 5 (by decide);
    norm_num only [Nat.cast_ofNat] at t g f; rw [T] at t; rw [G] at g; rw [F] at f;
    constructor
    · by_contra! n;
      exact t (W 2 0 0 0 a i j c (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    · constructor
      · by_contra! n;
        exact f (W 0 0 0 2 a i j c (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega))
      · by_contra! n;
        exact g (W 0 1 1 0 a i j c (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _))
  · rintro ⟨H, C, D⟩ p hp dv
    have N := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp dv);
    rw [wordNorm s b B S, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis b] at N
    have pp : p ∣ num a (i + j) c :=
      (dvd_pow_self _ (by decide : Fintype.card (Fin 2) ≠ 0)).trans N
    have primeEq {q : ℕ} (Q : q.Prime) (d : p ∣ q) : p = q :=
      ((Nat.dvd_prime Q).mp d).resolve_left hp.ne_one
    have E : p = 2 ∨ p = 3 ∨ p = 5 := by
      rcases hp.dvd_mul.mp pp with d | d
      · rcases hp.dvd_mul.mp d with d | d
        · exact Or.inl (primeEq Nat.prime_two (hp.dvd_of_dvd_pow d))
        · exact Or.inr (Or.inl (primeEq Nat.prime_three (hp.dvd_of_dvd_pow d)))
      · exact Or.inr (Or.inr (primeEq (by decide) (hp.dvd_of_dvd_pow d)))
    have n : word s a i j c ≠ 0 := by
      intro h; have M := wordNorm s b B S a i j c;
      rw [h, map_zero] at M; exact (by dsimp [num]; positivity : 0 < num a (i + j) c).ne M
    have U := valuation s b B S a i j c
    rcases E with rfl | rfl | rfl
    · norm_num only [Nat.cast_ofNat] at dv; rw [T] at dv; have L := ordLe n dv (A s);
      rw [(valuation s b B S 2 0 0 0).1, U.1] at L; omega
    · norm_num only [Nat.cast_ofNat] at dv; rw [G] at dv; have L := ordLe n dv (P s);
      have R := ordLe n dv (Q s); rw [(valuation s b B S 0 1 1 0).2.1, U.2.1] at L;
      rw [(valuation s b B S 0 1 1 0).2.2.1, U.2.2.1] at R; omega
    · norm_num only [Nat.cast_ofNat] at dv; rw [F] at dv; have L := ordLe n dv (V s);
      rw [(valuation s b B S 0 0 0 2).2.2.2, U.2.2.2] at L; omega

private abbrev good (a b c : ℕ) (u v : ℤ) (i : Fin (b + 1)) :=
  ((a : ℤ) + c) ≡ u [ZMOD 2] ∧ (2 * (i : ℤ) - b + 2 * c) ≡ v [ZMOD 4]

include B S in
private lemma counts (a e c : ℕ) (u v : ℤ) (H : Ideal (𝓞 K) → Prop) :
    Nat.card
        { I : Ideal (𝓞 K) //
          Ideal.absNorm I = num a e c ∧ cls I = cls (A s) ^ u * cls (P s) ^ v ∧ H I } =
      Nat.card { i : Fin (e + 1) // good a e c u v i ∧ H (word s a i (e - i) c) } := by
  classical
  let f (i : Fin (e + 1)) := word s a i (e - i) c
  have L (i : Fin (e + 1)) : cls (f i) = cls (A s) ^ u * cls (P s) ^ v ↔ good a e c u v i :=
    by
    rw [label s b B S]; have := i.isLt; dsimp [good];
    rw [Nat.cast_sub (by omega : (i : ℕ) ≤ e)]; ring
  let h (i : { i : Fin (e + 1) // good a e c u v i ∧ H (f i) }) :
    { I : Ideal (𝓞 K) //
      Ideal.absNorm I = num a e c ∧ cls I = cls (A s) ^ u * cls (P s) ^ v ∧ H I } :=
    ⟨f i, by rw [wordNorm s b B S, Nat.add_sub_of_le (by have := i.val.isLt; omega)],
      (L _).mpr i.prop.1, i.prop.2⟩
  apply Nat.card_congr (Equiv.ofBijective h _).symm; constructor
  · intro i j E; apply Subtype.ext; apply Fin.ext;
    have G := congrArg (fun w ↦ ord (P s) w.val) E;
    exact
      ((valuation s b B S a i.val _ c).2.1.symm.trans G).trans
        (valuation s b B S a j.val _ c).2.1
  · rintro ⟨I, N, C, W⟩; obtain ⟨i, hi, E⟩ := factors s b B S a e c I N;
    let j : Fin (e + 1) := ⟨i, by omega⟩; have F : I = f j := E; rw [F] at C W;
    exact ⟨⟨j, (L j).mp C, W⟩, Subtype.ext F.symm⟩

include B S in
private lemma twoUnits (u : (𝓞 K)ˣ) : u.val = 1 ∨ u.val = -1 := by
  have N : Ideal.absNorm (gen u.val) = 1 := by
    rw [Ideal.absNorm_eq_one_iff];
    exact Ideal.span_singleton_eq_top.mpr u.isUnit
  let x := b.repr u.val 0; let y := b.repr u.val 1;
  have E : elt s x y = u.val := coord s b B _
  change Ideal.absNorm (Ideal.span {_}) = 1 at N;
  rw [Ideal.absNorm_span_singleton, ← E, norm s b B S] at N
  have X : x ^ 2 + 65 * y ^ 2 = 1 := by
    have J := congrArg (fun n : ℕ ↦ (n : ℤ)) N;
    simpa [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + 65 * y ^ 2)] using J
  have Y : y = 0 := by by_contra h; nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]
  rw [Y] at E X; have M : (x - 1) * (x + 1) = 0 := by nlinarith
  have J : x = 1 ∨ x = -1 := by rcases mul_eq_zero.mp M with M | M <;> omega
  rcases J with J | J <;> rw [← E, J] <;> simp [elt]

include B S in
private lemma elements (n : ℕ) (N : n ≠ 0) (H : Ideal (𝓞 K) → Prop) :
    Nat.card { p : ℤ × ℤ // p.1 ^ 2 + 65 * p.2 ^ 2 = n ∧ H (gen (elt s p.1 p.2)) } =
      2 * Nat.card { I : Ideal (𝓞 K) // Ideal.absNorm I = n ∧ cls I = 1 ∧ H I } := by
  classical
  let Y := { I : Ideal (𝓞 K) // Ideal.absNorm I = n ∧ cls I = 1 ∧ H I };
  let X := { p : ℤ × ℤ // p.1 ^ 2 + 65 * p.2 ^ 2 = n ∧ H (gen (elt s p.1 p.2)) }
  have ex (I : Y) : ∃ z : 𝓞 K, gen z = I.val := by
    obtain ⟨z, E⟩ := (clprincipal I.val).mp I.prop.2.1; exact ⟨z, E.symm⟩
  let z (I : Y) := Classical.choose (ex I);
  have Z (I : Y) : gen (z I) = I.val := Classical.choose_spec (ex I)
  let w (p : Bool × Y) := if p.1 then -(z p.2) else z p.2;
  have W (p : Bool × Y) : gen (w p) = p.2.val := by
    rcases p with ⟨g, I⟩;
    cases g <;> simpa [w, gen] using Z I
  have nr (x y : ℤ) : (Ideal.absNorm (gen (elt s x y)) : ℤ) = x ^ 2 + 65 * y ^ 2 := by
    rw [Ideal.absNorm_span_singleton, norm s b B S, Int.natCast_natAbs,
      abs_of_nonneg (by positivity)]
  let f (p : Bool × Y) : X :=
    ⟨(b.repr (w p) 0, b.repr (w p) 1), by rw [← nr, coord s b B, W, p.2.prop.1], by
      rw [coord s b B, W]; exact p.2.prop.2.2⟩
  have inj : Function.Injective f := by
    rintro ⟨g, I⟩ ⟨h, J⟩ E; have X := congrArg (fun p : X ↦ elt s p.val.1 p.val.2) E;
    change elt s _ _ = elt s _ _ at X; rw [coord s b B, coord s b B] at X
    have ij : I = J :=
      Subtype.ext ((W (g, I)).symm.trans ((congrArg gen X).trans (W (h, J))));
    subst J; congr 1
    have non : z I ≠ 0 := by
      intro h; have T := I.prop.1; rw [← Z, h] at T;
      simp [gen, N.symm] at T
    cases g <;> cases h <;>
      first
      | rfl
      | dsimp [w] at X;
        exact
          False.elim
            (non
              (by
                first
                | exact neg_eq_self.mp X
                | exact neg_eq_self.mp X.symm))
  have sur : Function.Surjective f := by
    rintro ⟨⟨a, d⟩, N, W⟩;
    let I : Y := ⟨gen (elt s a d), by exact_mod_cast ((nr a d).trans N), clspan _, W⟩
    obtain ⟨u, U⟩ := Ideal.span_singleton_eq_span_singleton.mp (Z I);
    have E : z I * (u : 𝓞 K) = elt s a d := U
    have sign : ∃ g : Bool, w (g, I) = elt s a d := by
      rcases twoUnits s b B S u with H | H;
      · exact ⟨false, by simpa [w, H] using E⟩
      · exact ⟨true, by simpa [w, H] using E⟩
    obtain ⟨g, G⟩ := sign; use (g, I); apply Subtype.ext; change (b.repr _ 0, b.repr _ 1) = _;
    rw [G, (rep s b B _ _).1, (rep s b B _ _).2]
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩).symm, Nat.card_prod]; simp [Y]

end SmoothMinusSixtyFive
open NumberField Ideal SmoothMinusSixtyFive
open scoped nonZeroDivisors
open Classical in
/-- **Smooth norms in the eight ideal classes of the minus-sixty-five field.**

Let $A$ be the prime over two and let $G$ be the prime over three dividing $4+\sqrt{-65}$.
For $N=2^a3^b5^c$, the ideals of norm $N$ in class $[A]^u[G]^v$ are counted by the indices
$0\le i\le b$ for which $a+c\equiv u\pmod2$ and $2i-b+2c\equiv v\pmod4$. The signed
representations by $x^2+65y^2$ are twice the count at $(u,v)=(0,0)$. For primitive pairs
retain only $a,c\le1$ and $i\in\{0,b\}$, counting a coincident endpoint once.

Source: Keith Conrad, [*Class Group Calculations*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf#page=5),
Example 2.6, p. 5 (ideal classes and principal products). The counts are derived here. -/
public theorem minus_sixty_five_smooth_norm_counts {K : Type*} [Field K] [NumberField K]
    (s : 𝓞 K) (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (B : ∀ i, b i = ![1, s] i) (S : s * s = -65)
    (a e c : ℕ) :
    let N : ℕ := 2 ^ a * 3 ^ e * 5 ^ c
    let cl (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
      if h : I = 0 then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero h⟩
    let A := cl (Ideal.span ({2, s - 1} : Set (𝓞 K)));
    let G := cl (Ideal.span ({3, s + 1} : Set (𝓞 K)))
    let D (u v : ℤ) (i : Fin (e + 1)) :=
      ((a : ℤ) + c) ≡ u [ZMOD 2] ∧ (2 * (i : ℤ) - e + 2 * c) ≡ v [ZMOD 4]
    (∀ u v : ℤ,
        Nat.card { I : Ideal (𝓞 K) // Ideal.absNorm I = N ∧ cl I = A ^ u * G ^ v } =
          Nat.card { i // D u v i }) ∧
      Nat.card { z : ℤ × ℤ // z.1 ^ 2 + 65 * z.2 ^ 2 = N } = 2 * Nat.card { i // D 0 0 i } ∧
        Nat.card { z : ℤ × ℤ // z.1 ^ 2 + 65 * z.2 ^ 2 = N ∧ z.1.gcd z.2 = 1 } =
          2 * Nat.card { i // D 0 0 i ∧ a ≤ 1 ∧ c ≤ 1 ∧ (i.val = 0 ∨ i.val = e) } := by
  classical
  intro N cl A G D
  have PA : A = cls (SmoothMinusSixtyFive.A s) := by
    simp [A, SmoothMinusSixtyFive.A, idl, cl, cls]
  have PG : G = cls (P s) := by
    change cls (Ideal.span {3, s + 1}) = cls (idl s 3 (-1));
    simp [idl]
  rw [PA, PG];
  change
    (∀ u v : ℤ,
        Nat.card
            { I : Ideal (𝓞 K) //
              Ideal.absNorm I = num a e c ∧
                cls I = cls (SmoothMinusSixtyFive.A s) ^ u * cls (P s) ^ v } =
          _) ∧
      _
  have non : num a e c ≠ 0 := by dsimp [num]; positivity
  constructor
  · intro u v; simpa only [and_true] using counts s b B S a e c u v (fun _ ↦ True)
  constructor
  · have H := elements s b B S (num a e c) non (fun _ ↦ True);
    simpa only [and_true] using
      H.trans
        (congrArg (2 * ·)
          (by
            simpa only [and_true, zpow_zero, one_mul] using
              counts s b B S a e c 0 0 (fun _ ↦ True)))
  · have H := elements s b B S (num a e c) non primitive;
    have C := counts s b B S a e c 0 0 primitive
    simp only [primPair s b B] at H; simp only [zpow_zero, one_mul, primWord s b B S] at C
    refine H.trans (congrArg (2 * ·) (C.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_))));
    intro i; have hi := i.isLt;
    change
      (good a e c 0 0 i ∧ a ≤ 1 ∧ c ≤ 1 ∧ (i.val = 0 ∨ e - i.val = 0)) ↔
        (good a e c 0 0 i ∧ a ≤ 1 ∧ c ≤ 1 ∧ (i.val = 0 ∨ i.val = e));
    have E : e - i.val = 0 ↔ i.val = e := by omega
    rw [E]

end MetaMathlibExt
