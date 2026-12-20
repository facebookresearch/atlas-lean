/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic

/-!
# The least integral normal-orbit index at conductor nine
-/

namespace NinthRealOrbit
open Matrix Finset Module
private abbrev V :=
  Fin 3 → ℤ

private def Q (a b : ℤ) : ℤ :=
  a ^ 2 - a * b + b ^ 2

private def orbit (m a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![m, m, m; a, -b, b - a; b, a - b, -a]

private lemma determinant (m a b : ℤ) : (orbit m a b).det = 3 * m * Q a b := by
  simp [orbit, det_fin_three, Q]; ring

private lemma positive (a b : ℤ) : 0 ≤ Q a b ∧ (Q a b = 0 ↔ a = 0 ∧ b = 0) := by
  have e : 4 * Q a b = (2 * a - b) ^ 2 + 3 * b ^ 2 := by dsimp [Q]; ring
  constructor
  · nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  · constructor
    · intro h
      have z : b = 0 := by
        by_contra n
        nlinarith [sq_pos_of_ne_zero n, sq_nonneg (2 * a - b)]
      subst b; simpa [Q] using h
    · rintro ⟨rfl, rfl⟩; decide

private lemma index (M : Matrix (Fin 3) (Fin 3) ℤ) (nz : M.det ≠ 0) :
    Nat.card (V ⧸ (Matrix.toLin' M).range) = M.det.natAbs := by
  let T := Matrix.toLin' M
  have inj : Function.Injective T := Matrix.mulVec_injective_of_det_ne_zero nz
  let E := LinearEquiv.ofInjective T inj; have eq := Submodule.natAbs_det_equiv T.range E
  change (LinearMap.det T).natAbs = _ at eq; rw [← eq]
  change (LinearMap.det (Matrix.toLin' M)).natAbs = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℤ (Fin 3))]
  change (LinearMap.toMatrix' (Matrix.toLin' M)).det.natAbs = _
  rw [LinearMap.toMatrix'_toLin']

private lemma absone (z : ℤ) : z.natAbs = 1 ↔ z = 1 ∨ z = -1 := by omega

private lemma sharp (m a b : ℤ) :
    (orbit m a b).det.natAbs = 3 ↔
      (m = 1 ∨ m = -1) ∧
        (a, b) ∈
          ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ)) := by
  rw [determinant, Int.natAbs_mul, Int.natAbs_mul]
  change 3 * m.natAbs * (Q a b).natAbs = 3 ↔ _
  rw [mul_assoc, show ∀ t : ℕ, 3 * t = 3 ↔ t = 1 by omega,
    show ∀ a b : ℕ, a * b = 1 ↔ a = 1 ∧ b = 1 by
      intro a b; constructor
      · intro h; exact ⟨Nat.dvd_one.mp ⟨b, h.symm⟩, Nat.dvd_one.mp ⟨a, by rw [mul_comm, h]⟩⟩
      · rintro ⟨rfl, rfl⟩; rfl,
    absone]
  apply and_congr_right; intro _
  have pos : 0 ≤ Q a b := (positive _ _).1
  rw [absone, or_iff_left (by omega : Q a b ≠ -1)]; constructor
  · intro h; have ea : 4 * Q a b = 3 * a ^ 2 + (2 * b - a) ^ 2 := by dsimp [Q]; ring
    have eb : 4 * Q a b = 3 * b ^ 2 + (2 * a - b) ^ 2 := by dsimp [Q]; ring
    have A : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> by_contra! n <;> nlinarith [sq_nonneg (2 * b - a)]
    have B : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> by_contra! n <;> nlinarith [sq_nonneg (2 * a - b)]
    obtain ⟨a0, a1⟩ := A; obtain ⟨b0, b1⟩ := B
    interval_cases a <;> interval_cases b <;>
      first
      | decide
      | norm_num [Q] at h
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rintro
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      decide

private def spin (x : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![x 0 - x 3, -x 2, -x 1, -x 3, -x 2 + x 5, -x 1 + x 4]

private def coords (m a b : ℤ) : Fin 6 → ℤ :=
  ![m, a - b, b - a, 0, -b, -a]

private lemma fixed (x : Fin 6 → ℤ) :
    spin x = x ↔ ∃! v : V, x = coords (v 0) (v 1) (v 2) := by
  constructor
  · intro h; have r := congrFun h 0; have j := congrFun h 1; have p := congrFun h 4
    have q := congrFun h 5; simp [spin] at r j p q
    refine ⟨![x 0, -x 5, -x 4], ?_, ?_⟩
    · funext i; fin_cases i <;> simp [coords] <;> omega
    · intro v e; have A := congrFun e 0; have B := congrFun e 4; have C := congrFun e 5
      simp [coords] at A B C; funext i; fin_cases i <;> simp <;> omega
  · rintro ⟨v, rfl, _⟩; funext i; fin_cases i <;> simp [spin, coords] <;> ring

private lemma evalSpin {R : Type*} [CommRing R] (z : R) (rel : z ^ 6 + z ^ 3 + 1 = 0)
    (x : Fin 6 → ℤ) :
    (∑ i : Fin 6, (x i : R) * (z ^ 8) ^ i.val) =
      ∑ i : Fin 6, (spin x i : R) * z ^ i.val := by
  have nine : z ^ 9 = 1 := by linear_combination (z ^ 3 - 1) * rel
  have eval (i : Fin 6) : (z ^ 8) ^ i.val = z ^ (8 * i.val % 9) := by
    rw [← pow_mul]
    nth_rw 1 [← Nat.mod_add_div (8 * i.val) 9]
    rw [pow_add, pow_mul, nine, one_pow, mul_one]
  simp_rw [eval]; simp [spin, Fin.sum_univ_succ]
  linear_combination (norm := ring_nf)
    ((x 1 : R) * z ^ 2 + (x 2 : R) * z + (x 3 : R)) * rel

private def mult {R : Type*} [CommRing R] (m a b : R) : Matrix (Fin 3) (Fin 3) R :=
  !![m, 2 * a - b, -a + 2 * b; a, m + b, a - b; b, a, m - b]

private lemma arith {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : t ^ 3 - 3 * t + 1 = 0) (e : Basis (Fin 3) ℚ K)
    (E : ∀ i, e i = (![1, t, t ^ 2 - 2] : Fin 3 → K) i) (m a b : ℚ) :
    let u : K := m + a * t + b * (t ^ 2 - 2)
    Algebra.trace ℚ K u = 3 * m ∧
      Algebra.norm ℚ u =
        m ^ 3 - 3 * m * (a ^ 2 - a * b + b ^ 2) - a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 -
          b ^ 3 := by
  intro u
  have repr (j : Fin 3) : u * e j = ∑ i : Fin 3, mult m a b i j • e i := by
    simp only [E, Fin.sum_univ_three, Algebra.smul_def]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero, mul_one, mult, of_apply, cons_val',
        cons_val_fin_one, eq_ratCast, cons_val_one, Matrix.cons_val, u]
    · simp only [Fin.mk_one, Fin.isValue, cons_val_one, cons_val_zero, mult, of_apply, cons_val',
        cons_val_fin_one, eq_ratCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, mul_one,
        Rat.cast_add, Matrix.cons_val, u]; linear_combination (b : K) * ht
    · simp only [Fin.reduceFinMk, Matrix.cons_val, mult, Fin.isValue, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, eq_ratCast, Rat.cast_add, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_ofNat, mul_one, cons_val_one, Rat.cast_sub, u]
      linear_combination ((a : K) + (b : K) * t) * ht
  have matrix : Algebra.leftMulMatrix e u = mult m a b := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, repr]; simp [Finsupp.single_apply]
  rw [Algebra.trace_eq_matrix_trace e, Algebra.norm_eq_matrix_det e, matrix]
  constructor <;> simp [mult, Matrix.trace, Fin.sum_univ_three, Matrix.det_fin_three] <;>
    ring

private lemma fixedRing {R : Type*} [CommRing R] (z : R) (eq : z ^ 6 + z ^ 3 + 1 = 0)
    (six : Basis (Fin 6) ℤ R) (pow : ∀ i, six i = z ^ i.val) (c : R ≃+* R)
    (conj : c z = z ^ 8) (y : R) :
    c y = y ↔
      ∃! w : V, y = (w 0 : R) + (w 1 : R) * (z + z ^ 8) + (w 2 : R) * (z ^ 2 + z ^ 7) := by
  let S (x : Fin 6 → ℤ) : R := ∑ i, (x i : R) * z ^ i.val
  have inv : Function.Injective S := by
    intro u v h
    have e (x : Fin 6 → ℤ) : S x = six.equivFun.symm x := by
      rw [Basis.equivFun_symm_apply]; simp only [S, pow, zsmul_eq_mul]
    rw [e, e] at h; exact six.equivFun.symm.injective h
  have gen (v : V) :
    S (coords (v 0) (v 1) (v 2)) =
      (v 0 : R) + (v 1 : R) * (z + z ^ 8) + (v 2 : R) * (z ^ 2 + z ^ 7) := by
    simp [S, coords, Fin.sum_univ_succ]
    linear_combination (norm := ring_nf) -((v 1 : R) * z ^ 2 + (v 2 : R) * z) * eq
  let x := six.equivFun y
  have sy : S x = y := by
    change ∑ i, (six.repr y i : ℤ) * z ^ i.val = y
    simpa only [pow, zsmul_eq_mul] using six.sum_repr y
  have cy : c (S x) = S (spin x) := by
    simp only [S, map_sum, map_mul, map_pow, map_intCast, conj]; exact evalSpin z eq x
  rw [← sy, cy, inv.eq_iff, fixed]; apply existsUnique_congr; intro v
  rw [← gen, inv.eq_iff]

private def hits : Finset V :=
  (Finset.univ.image fun u : Fin 2 × Fin 6 =>
    ![if u.1 = 0 then 1 else -1,
      (![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] : Fin 6 → ℤ × ℤ) u.2 |>.1,
      (![(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] : Fin 6 → ℤ × ℤ) u.2 |>.2])

private lemma minimizers :
    Nat.card { v : V // (orbit (v 0) (v 1) (v 2)).det.natAbs = 3 } = 12 := by
  classical
  have test (v : V) : (orbit (v 0) (v 1) (v 2)).det.natAbs = 3 ↔ v ∈ hits := by
    rw [sharp]; constructor
    · rintro ⟨hm, hab⟩; have a : v 0 = 1 ∨ v 0 = -1 := hm
      rcases a with a | a <;>
              simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hab <;>
            rcases hab with e | e | e | e | e | e <;>
          obtain ⟨b, c⟩ := e <;>
        have h : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
      all_goals nth_rw 1 [h]; rw [a, b, c]; decide +kernel
    · rintro h; obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp h
      fin_cases i <;> fin_cases j <;> decide +kernel
  rw [Nat.card_congr (Equiv.subtypeEquivRight test), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide +kernel

private lemma cycle {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : t ^ 3 - 3 * t + 1 = 0) (g : K ≃ₐ[ℚ] K) (h : g t = t ^ 2 - 2) (m a b : ℤ) :
    g ((m : K) + a * t + b * (t ^ 2 - 2)) =
      m + (-b : ℤ) * t + (a - b : ℤ) * (t ^ 2 - 2) := by
  simp only [map_add, map_mul, map_sub, map_pow, map_intCast, map_ofNat, h, Int.cast_neg,
    Int.cast_sub]
  linear_combination (norm := ring_nf) (b : K) * t * ht

open NumberField IsCyclotomicExtension

private lemma actual (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {9} ℚ K] :
    let z := (zeta_spec 9 ℚ K).toInteger
    ∃ c : 𝓞 K ≃+* 𝓞 K, c z = z ^ 8 ∧ (z + z ^ 8) ^ 3 - 3 * (z + z ^ 8) + 1 = 0 ∧
      (z + z ^ 8) ^ 2 - 2 = z ^ 2 + z ^ 7 ∧ ∀ y : 𝓞 K, c y = y ↔
        ∃! v : Fin 3 → ℤ, y = (v 0 : 𝓞 K) + v 1 * (z + z ^ 8) + v 2 * (z ^ 2 + z ^ 7) := by
  intro z
  let h := zeta_spec 9 ℚ K
  let p := h.integralPowerBasis
  have hd : p.dim = 6 := h.integralPowerBasis_dim.trans (by decide)
  let b := p.basis.reindex (finCongr hd)
  have hp (i : Fin 6) : b i = z ^ i.val := by
    rw [Basis.reindex_apply, p.basis_eq_pow, h.integralPowerBasis_gen]; rfl
  have nine : z ^ 9 = 1 := h.toInteger_isPrimitiveRoot.pow_eq_one
  have n : z ^ 3 - 1 ≠ 0 := by
    intro e
    exact (by decide : ¬9 ∣ 3) (h.toInteger_isPrimitiveRoot.dvd_of_pow_eq_one 3 (sub_eq_zero.mp e))
  have eq : z ^ 6 + z ^ 3 + 1 = 0 := by
    apply (mul_eq_zero.mp (show (z ^ 3 - 1) * (z ^ 6 + z ^ 3 + 1) = 0 by
      linear_combination nine)).resolve_left n
  let e := (autEquivPow K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 9))).symm
    (ZMod.unitOfCoprime 8 (by decide))
  let c := RingOfIntegers.mapRingEquiv e.toRingEquiv
  have cz : c z = z ^ 8 := by
    apply RingOfIntegers.ext
    exact autEquivPow_symm_apply_zeta K (Polynomial.cyclotomic.irreducible_rat (by decide))
      (ZMod.unitOfCoprime 8 (by decide))
  have p16 : z ^ 16 = z ^ 7 := by rw [show 16 = 9 + 7 by decide, pow_add, nine, one_mul]
  have p24 : z ^ 24 = z ^ 6 := by
    rw [show 24 = 9 * 2 + 6 by decide, pow_add, pow_mul, nine, one_pow, one_mul]
  refine ⟨c, cz, ?_, ?_, fixedRing z eq b hp c cz⟩
  · linear_combination (norm := ring) eq + p24 + (3 * z) * p16 + (3 * z) * nine
  · linear_combination (norm := ring) p16 + 2 * nine

/-- **The least integral normal-orbit index in the real ninth cyclotomic field.**
Let the first period be the sum of a primitive ninth root and its inverse, and
let the second be the square of the first minus two. Together with one these
form an integral basis of the real cubic field. Write an integer in that basis
with coordinates $m,a,b$, and put $Q=a^2-ab+b^2$. Its trace is $3m$ and its
norm is $m^3-3mQ-a^3+6a^2b-3ab^2-b^3$. The conjugate orbit spans precisely
when $m$ and the pair $(a,b)$ are both nonzero. Its index is then $3|m|Q$.
The minimum is three, attained by twelve elements, so no integral normal basis
exists.

Use the cyclotomic power integral basis in the full field and complex
conjugation acting on the root by inversion. Taking its fixed integers gives
the real integral basis. For the trace and norm use the rational basis
obtained by scalar extension; the generator sending the first period to the
second gives the three orbit columns. Index refers to the additive index in
the full integer ring, not the discriminant of one power generator.

Source: Robert B. Ash, [*A Course in Algebraic Number Theory*](https://faculty.math.illinois.edu/~r-ash/Ant/AntChapter2.pdf#page=5),
§2.1, problem 1, p. 5, with the power integral basis from §7.1 (not read; unverified). The exercise
asks for the trace and norm of the squared generator; the orbit index and
minimizers are derived here. -/
public theorem least_normal_orbit_index_in_the_real_ninth_cyclotomic_field :
    (∀ (K : Type) [Field K] [CharZero K] [IsCyclotomicExtension {9} ℚ K],
      let z := (zeta_spec 9 ℚ K).toInteger
      ∃ c : 𝓞 K ≃+* 𝓞 K, c z = z ^ 8 ∧ (z + z ^ 8) ^ 3 - 3 * (z + z ^ 8) + 1 = 0 ∧
        (z + z ^ 8) ^ 2 - 2 = z ^ 2 + z ^ 7 ∧ ∀ y : 𝓞 K, c y = y ↔
          ∃! v : Fin 3 → ℤ, y = (v 0 : 𝓞 K) + v 1 * (z + z ^ 8) + v 2 * (z ^ 2 + z ^ 7)) ∧
      (∀ (K : Type) [Field K] [CharZero K] (t : K),
          t ^ 3 - 3 * t + 1 = 0 →
            ∀ e : Basis (Fin 3) ℚ K,
              (∀ i, e i = (![1, t, t ^ 2 - 2] : Fin 3 → K) i) →
                ∀ m a b : ℚ,
                  let u : K := m + a * t + b * (t ^ 2 - 2)
                  Algebra.trace ℚ K u = 3 * m ∧
                    Algebra.norm ℚ u =
                      m ^ 3 - 3 * m * (a ^ 2 - a * b + b ^ 2) - a ^ 3 + 6 * a ^ 2 * b -
                          3 * a * b ^ 2 -
                        b ^ 3) ∧
        (∀ (K : Type) [Field K] [CharZero K] (t : K),
            t ^ 3 - 3 * t + 1 = 0 →
              ∀ g : K ≃ₐ[ℚ] K,
                g t = t ^ 2 - 2 →
                  ∀ m a b : ℤ,
                    g ((m : K) + a * t + b * (t ^ 2 - 2)) =
                      m + (-b : ℤ) * t + (a - b : ℤ) * (t ^ 2 - 2)) ∧
          let M (m a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
            !![m, m, m; a, -b, b - a; b, a - b, -a]
          (∀ m a b : ℤ,
              ((M m a b).det ≠ 0 ↔ m ≠ 0 ∧ (a ≠ 0 ∨ b ≠ 0)) ∧
                ((M m a b).det ≠ 0 →
                  Nat.card ((Fin 3 → ℤ) ⧸ (Matrix.toLin' (M m a b)).range) =
                    3 * m.natAbs * (a ^ 2 - a * b + b ^ 2).natAbs)) ∧
            IsLeast {n : ℕ | ∃ m a b : ℤ, (M m a b).det ≠ 0 ∧ n = (M m a b).det.natAbs}
                3 ∧
              Nat.card { v : Fin 3 → ℤ // (M (v 0) (v 1) (v 2)).det.natAbs = 3 } = 12 := by
  refine ⟨actual, fun _ _ _ => arith, fun _ _ _ => cycle, ?_⟩; intro M
  refine ⟨?_, ⟨⟨1, 1, 0, by decide, by decide⟩, ?_⟩, minimizers⟩
  · intro m a b; change (_ ↔ _) ∧ ((orbit m a b).det ≠ 0 → _); constructor
    · change (orbit m a b).det ≠ 0 ↔ _; simp [determinant, (positive a b).2]; tauto
    · intro h; change Nat.card (V ⧸ (Matrix.toLin' (orbit m a b)).range) = _
      rw [index _ h, determinant, Int.natAbs_mul, Int.natAbs_mul]; rfl
  · rintro n ⟨m, a, b, h, rfl⟩; change (orbit m a b).det ≠ 0 at h; rw [determinant] at h
    change 3 ≤ (orbit m a b).det.natAbs; rw [determinant, Int.natAbs_mul, Int.natAbs_mul]
    have p := Int.natAbs_pos.mpr (right_ne_zero_of_mul h)
    have q := Int.natAbs_pos.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    change 3 ≤ 3 * m.natAbs * (Q a b).natAbs; nlinarith [Nat.mul_pos q p]


end NinthRealOrbit
