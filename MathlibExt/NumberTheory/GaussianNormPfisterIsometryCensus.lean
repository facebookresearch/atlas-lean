/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.Bilinear
public import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# A rational isometry census for Gaussian norm forms
-/

namespace GaussianPfister
open Matrix Finset HilbertSymbol
private abbrev bad : Fin 4 → ℕ :=
  ![3, 7, 11, 19]

private abbrev good : Fin 4 → ℕ :=
  ![2, 5, 13, 17]

private abbrev tag :=
  Bool × Finset (Fin 4) × Finset (Fin 4)

private def sign (b : Bool) : ℤ :=
  if b then -1 else 1

private def value (t : tag) : ℤ :=
  sign t.1 * (∏ i ∈ t.2.1, (bad i : ℤ)) * (∏ i ∈ t.2.2, (good i : ℤ))

private noncomputable abbrev D {F : Type*} [Field F] (d : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.diagonal ![1, 1, -d, -d]

private abbrev iso {F : Type*} [Field F] (d e : F) : Prop :=
  ∃ M : Matrix (Fin 4) (Fin 4) F, M.det ≠ 0 ∧ M.transpose * D e * M = D d

private abbrev normed {F : Type*} [Field F] (d : F) : Prop :=
  ∃ x y : F, x ^ 2 + y ^ 2 = d

private lemma isoMul {F : Type*} [Field F] {a b c : F} (h : iso a b) (k : iso b c) :
    iso a c := by
  obtain ⟨M, hm, em⟩ := h; obtain ⟨N, hn, en⟩ := k
  exact
    ⟨N * M, by rw [det_mul]; exact mul_ne_zero hn hm, by
      rw [transpose_mul, ← em, ← en]
      simp only [mul_assoc]⟩

private lemma rev {F : Type*} [Field F] {a b : F} (h : iso a b) : iso b a := by
  obtain ⟨M, nz, eq⟩ := h; have u := isUnit_iff_ne_zero.mpr nz
  refine ⟨M⁻¹, by rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero nz, ?_⟩
  rw [← eq, mul_assoc _ _ M⁻¹, mul_assoc _ M M⁻¹, mul_nonsing_inv M u, mul_one, ←
    mul_assoc, ← transpose_mul, mul_nonsing_inv M u, transpose_one, one_mul]

private lemma fromNorm {F : Type*} [Field F] (e a b : F) (ne : a ^ 2 + b ^ 2 ≠ 0) :
    iso (e * (a ^ 2 + b ^ 2)) e := by
  let M : Matrix (Fin 4) (Fin 4) F := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, a, -b; 0, 0, b, a]
  have det : M.det = a ^ 2 + b ^ 2 := by
    dsimp [M]
    simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring
  refine ⟨M, det.trans_ne ne, ?_⟩; ext i j
  fin_cases i <;> fin_cases j <;>
      simp [M, D, Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply] <;>
    ring

private lemma isoMap {F K : Type*} [Field F] [Field K] (f : F →+* K) {a b : F}
    (h : iso a b) : iso (f a) (f b) := by
  obtain ⟨M, nz, eq⟩ := h
  let g : Matrix (Fin 4) (Fin 4) F →+* Matrix (Fin 4) (Fin 4) K := f.mapMatrix
  have gd (x : F) : g (D x) = D (f x) := by
    ext i j; change f ((D x) i j) = _
    rw [D, D, diagonal_apply, diagonal_apply]; split_ifs with h
    · fin_cases i <;> simp
    · exact map_zero _
  refine ⟨g M, ?_, ?_⟩
  · change (f.mapMatrix M).det ≠ 0; rw [← RingHom.map_det]
    exact fun z => nz (f.injective (z.trans (map_zero f).symm))
  · have k := congrArg g eq; rw [map_mul, map_mul, gd, gd] at k; exact k

private abbrev quad {F : Type*} [Field F] (d : F) (v : Fin 4 → F) : F :=
  v 0 ^ 2 + v 1 ^ 2 - d * (v 2 ^ 2 + v 3 ^ 2)

private lemma isotropic {F : Type*} [Field F] [CharZero F] {d : F} (v : Fin 4 → F)
    (nv : v ≠ 0) (zero : quad d v = 0) : normed d := by
  let a := v 0; let b := v 1; let c := v 2; let e := v 3
  change a ^ 2 + b ^ 2 - d * (c ^ 2 + e ^ 2) = 0 at zero
  by_cases z : c ^ 2 + e ^ 2 = 0
  · have first : a ^ 2 + b ^ 2 = 0 := by rwa [z, mul_zero, sub_zero] at zero
    have aux {s t : F} (eq : s ^ 2 + t ^ 2 = 0) (nz : s ≠ 0 ∨ t ≠ 0) :
      ∃ i : F, i ^ 2 = -1 := by
      have tn : t ≠ 0 := by
        intro h
        rw [h, zero_pow (by decide : 2 ≠ 0), add_zero, sq_eq_zero_iff] at eq
        exact nz.elim (fun n => n eq) (fun n => n h)
      exact ⟨s / t, by field_simp; linear_combination eq⟩
    have it : ∃ i : F, i ^ 2 = -1 := by
      by_cases t : a ≠ 0 ∨ b ≠ 0
      · exact aux first t
      apply aux z; by_contra! h; push Not at t; apply nv; funext j
      fin_cases j <;>
        first
        | exact t.1
        | exact t.2
        | exact h.1
        | exact h.2
    obtain ⟨i, hi⟩ := it
    exact
      ⟨(d + 1) / 2, i * (d - 1) / 2, by
        linear_combination (norm := ring_nf) (d - 1) ^ 2 / 4 * hi⟩
  · refine ⟨(a * c + b * e) / (c ^ 2 + e ^ 2), (b * c - a * e) / (c ^ 2 + e ^ 2), ?_⟩
    field_simp; linear_combination (c ^ 2 + e ^ 2) * zero

private lemma invariant {F : Type*} [Field F] [CharZero F] {d e : F} (h : iso d e) :
    normed d ↔ normed e := by
  suffices f : ∀ a b : F, iso a b → normed a → normed b from ⟨f d e h, f e d (rev h)⟩
  rintro a b ⟨M, nz, eq⟩ ⟨x, y, hy⟩; let v : Fin 4 → F := ![x, y, 1, 0]
  have nv : v ≠ 0 := fun z => one_ne_zero (congrFun z 2)
  have vm : M *ᵥ v ≠ 0 := by
    intro z; apply nv
    calc
      v = (M⁻¹ * M) *ᵥ v := by
        rw [nonsing_inv_mul M (isUnit_iff_ne_zero.mpr nz), one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, z, mulVec_zero]
  have dot (d : F) (w : Fin 4 → F) : w ⬝ᵥ ((D d) *ᵥ w) = quad d w := by
    simp [dotProduct, D, mulVec_diagonal, Fin.sum_univ_succ, quad]; ring
  apply isotropic _ vm
  rw [← dot, show (D b) *ᵥ (M *ᵥ v) = (D b * M) *ᵥ v from mulVec_mulVec .., ←
    vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← mul_assoc, eq, dot]
  dsimp [quad, v]; linear_combination hy

private lemma normMul {F : Type*} [Field F] (x y : F) (u : normed x) (v : normed y) :
    normed (x * y) := by
  obtain ⟨a, b, rfl⟩ := u; obtain ⟨c, d, rfl⟩ := v
  exact ⟨a * c - b * d, a * d + b * c, by ring⟩

private lemma goodNorm (S : Finset (Fin 4)) : normed ((∏ i ∈ S, (good i : ℤ)) : ℚ) := by
  push_cast
  induction S using Finset.cons_induction_on with
  | empty => exact ⟨1, 0, by simp⟩
  | cons i s h ih =>
    rw [prod_cons]; apply normMul _ _ _ ih; fin_cases i
    · exact ⟨1, 1, by norm_num [good]⟩
    · exact ⟨1, 2, by norm_num [good]⟩
    · exact ⟨2, 3, by norm_num [good]⟩
    · exact ⟨1, 4, by norm_num [good]⟩

private def base (t : tag) : ℤ :=
  sign t.1 * ∏ i ∈ t.2.1, (bad i : ℤ)

private lemma reduce (t : tag) : iso (value t : ℚ) (base t : ℚ) := by
  obtain ⟨a, b, eq⟩ := goodNorm t.2.2
  have nz : ((∏ i ∈ t.2.2, (good i : ℤ)) : ℚ) ≠ 0 := by
    push_cast
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    exact_mod_cast (by decide : ∀ i : Fin 4, good i ≠ 0) i
  have h := fromNorm (base t : ℚ) a b (eq.trans_ne nz); rw [eq] at h
  simpa only [value, base, Int.cast_mul, Int.cast_prod, Int.cast_natCast] using h

private noncomputable def charH (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ →* ℤ :=
  { toFun := fun u => padicHilbertSymbol p u (-1),
    map_one' := by
      rw [show padicHilbertSymbol p 1 (-1) = hilbertSymbol ℚ_[p] 1 (-1) from rfl,
        hilbertSymbol.eq_one_iff]
      exact ⟨1, 0, by simp⟩,
    map_mul' := fun _ _ => padicHilbertSymbol.mul_left .. }

private lemma charNorm {p : ℕ} [Fact p.Prime] (u : ℚ_[p]ˣ) :
    charH p u = 1 ↔ normed (u : ℚ_[p]) := by
  change hilbertSymbol ℚ_[p] u (-1) = 1 ↔ _
  rw [hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq (by norm_num : (2 : ℚ_[p]) ≠ 0)]
  simp only [normed, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add]
  exact exists_congr (fun _ => exists_congr fun _ => eq_comm)

private lemma primes (i : Fin 4) : (bad i).Prime ∧ bad i ≠ 2 :=
  (by decide : ∀ i : Fin 4, (bad i).Prime ∧ bad i ≠ 2) i

private noncomputable def atP (p : ℕ) [Fact p.Prime] (i : Fin 4) : ℚ_[p]ˣ :=
  Units.mk0 (bad i) (by exact_mod_cast (primes i).1.ne_zero)

private lemma up {p : ℕ} [Fact p.Prime] (i : Fin 4) (h : p ≠ bad i) :
    IsUnit (bad i : ℤ_[p]) := by
  apply PadicInt.isUnit_iff.mpr; apply le_antisymm (PadicInt.norm_le_one _)
  apply le_of_not_gt; intro low
  have dvd : p ∣ bad i := by
    exact_mod_cast
      (PadicInt.norm_int_lt_one_iff_dvd (bad i : ℤ)).mp
        (by simpa only [Int.cast_natCast] using low)
  exact h ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (primes i).1).mp dvd)

private lemma oddChar (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (i : Fin 4) :
    charH p (atP p i) = if p = bad i then -1 else 1 := by
  by_cases h : p = bad i
  · subst p; rw [ite_eq_left rfl]; change padicHilbertSymbol (bad i) _ _ = _
    rw [padicHilbertSymbol.eq_formula_of_ne_two odd _ _ 1 0 1 (-1) (by simp [atP])
        (by simp)]
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, Int.natAbs_one,
      Int.natAbs_zero, pow_zero, mul_one, pow_one, mul_zero, zero_mul, one_mul]
    exact
      (by decide +kernel :
          ∀ i : Fin 4,
            @legendreSym (bad i) ⟨(primes i).1⟩ ((-1 : ZMod (bad i)).val : ℤ) = -1)
        i
  · rw [ite_eq_right h]; let u : ℤ_[p]ˣ := (up i h).unit
    have e : atP p i = unitZpToQp u :=
      Units.ext
        (by change (bad i : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]); rw [(up i h).unit_spec]; rfl)
    rw [e]; exact hilbert_symbol_units_eq_one_of_odd _ odd u (-1)

private lemma twoChar (i : Fin 4) : charH 2 (atP 2 i) = -1 := by
  have h : 2 ≠ bad i := (primes i).2.symm; let u : ℤ_[2]ˣ := (up i h).unit
  have eu : (u : ℤ_[2]) = (bad i : ℕ) := (up i h).unit_spec
  change padicHilbertSymbol 2 _ _ = _
  rw [padicHilbertSymbol.eq_formula_two _ _ 0 0 u (-1) (by simp [atP, eu]) (by simp), eu,
    map_natCast]
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  fin_cases i <;> decide +kernel

private noncomputable def baseUnit (p : ℕ) [Fact p.Prime] (t : tag) : ℚ_[p]ˣ :=
  (if t.1 then -1 else 1) * ∏ i ∈ t.2.1, atP p i

private lemma baseVal (p : ℕ) [Fact p.Prime] (t : tag) :
    (baseUnit p t : ℚ_[p]) = (base t : ℚ_[p]) := by
  obtain ⟨b, S, T⟩ := t
  cases b <;> simp [baseUnit, base, sign, atP, Int.cast_prod]

private lemma oddProfile (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) (t : tag) :
    normed (value t : ℚ_[p]) ↔ ∀ i ∈ t.2.1, bad i ≠ p := by
  have comp := isoMap (Rat.castHom ℚ_[p]) (reduce t)
  simp only [Rat.coe_castHom, Rat.cast_intCast] at comp
  rw [invariant comp, ← baseVal, ← charNorm]; rw [baseUnit, map_mul, map_prod]
  have one : charH p (-1) = 1 := hilbert_symbol_units_eq_one_of_odd p odd (-1) (-1)
  have sign : charH p (if t.1 then -1 else 1) = 1 := by split <;> simp [one]
  rw [sign, one_mul]; simp_rw [oddChar p odd]; by_cases yes : ∃ i ∈ t.2.1, p = bad i
  · obtain ⟨i, hi, rfl⟩ := yes; have inj : Function.Injective bad := by decide +kernel
    rw [prod_eq_single i (fun j _ ne => ite_eq_right (fun e => ne (inj e.symm)))
        (fun no => (no hi).elim),
      ite_eq_left rfl]
    exact iff_of_false (by decide) (fun all => all i hi rfl)
  · push Not at yes; rw [prod_eq_one (fun i hi => ite_eq_right (yes i hi))]
    exact iff_of_true rfl (fun i hi => (yes i hi).symm)

private lemma twoProfile (t : tag) :
    normed (value t : ℚ_[2]) ↔ Even (t.2.1.card + t.1.toNat) := by
  have comp := isoMap (Rat.castHom ℚ_[2]) (reduce t)
  simp only [Rat.coe_castHom, Rat.cast_intCast] at comp
  rw [invariant comp, ← baseVal, ← charNorm, baseUnit, map_mul, map_prod]
  have neg : charH 2 (-1) = -1 := by
    change padicHilbertSymbol 2 _ _ = _
    rw [padicHilbertSymbol.eq_formula_two _ _ 0 0 (-1) (-1) (by simp) (by simp)]
    simp only [Units.val_neg, Units.val_one, map_neg, map_one]; decide
  simp only [twoChar, prod_const]
  have sign : charH 2 (if t.1 then -1 else 1) = (-1) ^ t.1.toNat := by
    cases t.1 <;> simp [neg]
  rw [sign, ← pow_add, add_comm, neg_one_pow_eq_one_iff_even]; decide

private lemma realProfile (t : tag) : normed (value t : ℝ) ↔ t.1 = false := by
  have pos : 0 < (∏ i ∈ t.2.1, (bad i : ℝ)) * (∏ i ∈ t.2.2, (good i : ℝ)) := by
    apply mul_pos <;> apply prod_pos <;> intro i _ <;> fin_cases i <;>
      norm_num [good, bad]
  obtain ⟨b, S, T⟩ := t
  change 0 < (∏ i ∈ S, (bad i : ℝ)) * (∏ i ∈ T, (good i : ℝ)) at pos; cases b
  · have e : 0 ≤ (value (false, S, T) : ℝ) := by
      simpa [value, sign, Int.cast_prod] using pos.le
    exact iff_of_true ⟨Real.sqrt _, 0, by rw [Real.sq_sqrt e]; ring⟩ rfl
  · have e : (value (true, S, T) : ℝ) < 0 := by
      simpa [value, sign, Int.cast_prod] using pos
    exact
      iff_of_false (fun ⟨x, y, h⟩ => by nlinarith [sq_nonneg x, sq_nonneg y])
        (by change true ≠ false; decide)

private lemma classify (t u : tag) :
    iso (value t : ℚ) (value u : ℚ) ↔ t.1 = u.1 ∧ t.2.1 = u.2.1 := by
  constructor
  · intro h; have real := isoMap (Rat.castHom ℝ) h
    simp only [Rat.coe_castHom, Rat.cast_intCast] at real; have eq := invariant real
    rw [realProfile, realProfile] at eq; constructor
    · cases a : t.1 <;> cases b : u.1 <;> simp_all
    · ext i; let _localPrimeForPfister : Fact (bad i).Prime := ⟨(primes i).1⟩
      have M := isoMap (Rat.castHom ℚ_[bad i]) h
      simp only [Rat.coe_castHom, Rat.cast_intCast] at M; have iff := invariant M
      rw [oddProfile _ (primes i).2, oddProfile _ (primes i).2] at iff
      have inj : Function.Injective bad := by decide +kernel
      have test (S : Finset (Fin 4)) : (∀ j ∈ S, bad j ≠ bad i) ↔ i ∉ S := by
        simp [inj.eq_iff]
      exact not_iff_not.mp ((test _).symm.trans (iff.trans (test _)))
  · rintro ⟨e, f⟩; have b : base t = base u := by simp only [base, e, f]
    exact isoMul (reduce t) (by rw [b]; exact rev (reduce u))

private lemma normIff {F : Type*} [Field F] [CharZero F] (d : F) (dn : d ≠ 0) :
    iso d 1 ↔ normed d := by
  constructor
  · intro h; exact (invariant h).mpr ⟨1, 0, by norm_num⟩
  · rintro ⟨a, b, h⟩; have eq := fromNorm 1 a b (h.trans_ne dn); rwa [h, one_mul] at eq

private def magnitude (t : tag) : ℕ :=
  (∏ i ∈ t.2.1, bad i) * (∏ i ∈ t.2.2, good i)

private lemma mag (t : tag) : (value t).natAbs = magnitude t := by
  cases h : t.1 <;> simp [value, magnitude, sign, h, Int.natAbs_mul]

private lemma ne (t : tag) : value t ≠ 0 := by
  have pos : 0 < magnitude t := by
    apply Nat.mul_pos <;> apply prod_pos <;> intro i _ <;> fin_cases i <;> decide
  intro z; rw [← mag, z] at pos; exact (by decide : ¬0 < (0 : ℤ).natAbs) pos

private lemma inject : Function.Injective value := by
  rintro ⟨b, s, u⟩ ⟨c, t, v⟩ eq
  have isoSelf : iso (value (b, s, u) : ℚ) (value (c, t, v) : ℚ) := by
    rw [eq]
    exact ⟨1, by simp, by simp⟩
  obtain ⟨rfl, rfl⟩ := (classify _ _).mp isoSelf; have m := congrArg Int.natAbs eq
  rw [mag, mag] at m
  change (∏ i ∈ s, bad i) * (∏ i ∈ u, good i) = (∏ i ∈ s, bad i) * (∏ i ∈ v, good i) at m
  have nz : 0 < ∏ i ∈ s, bad i := prod_pos (fun i _ => (primes i).1.pos)
  have z := Nat.eq_of_mul_eq_mul_left nz m
  have unique : Function.Injective (fun S : Finset (Fin 4) => ∏ i ∈ S, good i) := by
    decide +kernel
  rw [unique z]

private lemma subsets (f : Fin 4 → ℕ) (prime : ∀ i, (f i).Prime) (S : Finset (Fin 4))
    (n : ℕ) (dvd : n ∣ ∏ i ∈ S, f i) : ∃ T ⊆ S, n = ∏ i ∈ T, f i := by
  induction S using Finset.induction generalizing n with
  | empty =>
    simp only [prod_empty, Nat.dvd_one] at dvd
    exact ⟨∅, Subset.rfl, by simpa using dvd⟩
  | insert i S hi ih =>
    rw [prod_insert hi] at dvd; obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp dvd
    obtain ⟨T, hT, e⟩ := ih _ hb; rcases (Nat.dvd_prime (prime i)).mp ha with ha | ha
    · exact ⟨T, hT.trans (subset_insert ..), by rw [ha, one_mul, e]⟩
    · exact
        ⟨insert i T, insert_subset_insert _ hT, by
          rw [prod_insert (fun h => hi (hT h)), ha, e]⟩

private lemma params : ∀ d : ℤ, d.natAbs ∣ 9699690 ↔ ∃ t : tag, value t = d := by
  have M : (∏ i : Fin 4, bad i) * (∏ i : Fin 4, good i) = 9699690 := by decide
  intro d; constructor
  · intro h; rw [← M] at h; obtain ⟨x, y, hx, hy, h⟩ := Nat.dvd_mul.mp h
    obtain ⟨s, _, hs⟩ := subsets bad (fun i => (primes i).1) _ _ hx
    obtain ⟨t, _, ht⟩ := subsets good (by decide) _ _ hy; rw [hs, ht] at h
    refine ⟨(decide (d < 0), s, t), ?_⟩; have e := congrArg (fun a : ℕ => (a : ℤ)) h
    push_cast at e
    by_cases neg : d < 0
    · rw [abs_of_neg neg] at e
      simp only [value, sign, neg, decide_true, ite_true, neg_one_mul]
      linear_combination -e
    · rw [abs_of_nonneg (le_of_not_gt neg)] at e; simpa [value, sign, neg] using e
  · rintro ⟨t, rfl⟩; rw [mag, ← M]
    exact
      Nat.mul_dvd_mul (prod_dvd_prod_of_subset _ _ _ (subset_univ _))
        (prod_dvd_prod_of_subset _ _ _ (subset_univ _))

private lemma fiber (t : tag) :
    Nat.card { u : tag // iso (value t : ℚ) (value u : ℚ) } = 16 := by
  let e : { u : tag // iso (value t : ℚ) (value u : ℚ) } ≃ Finset (Fin 4) :=
    { toFun := fun x => x.val.2.2,
      invFun := fun s => ⟨(t.1, t.2.1, s), (classify ..).mpr ⟨rfl, rfl⟩⟩,
      left_inv := by
        rintro ⟨⟨b, S, T⟩, h⟩; obtain ⟨a, c⟩ := (classify ..).mp h
        apply Subtype.ext; exact Prod.ext a (Prod.ext c rfl),
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- **A rational isometry census for Gaussian norm Pfister forms.** Take the signed
squarefree divisors of the product of the eight primes from two through nineteen.
For each parameter $d$ use the diagonal form with coefficients $1,1,-d,-d$.
The 512 parameters give 32 rational isometry classes of size sixteen. The class of $d$ is determined
by its sign and by the set of primes among $3,7,11,19$ dividing it; these primes are precisely the
anisotropic odd places. The real place is anisotropic for a negative parameter, and two is
anisotropic when the size of the subset plus the indicator of a negative sign is odd. All other
places are hyperbolic. Sixteen forms, constituting one class, are globally hyperbolic.

Here hyperbolic means isometric to the form with parameter one. Over a field
of characteristic zero, a nonzero isotropic vector gives a representation of
the parameter as a sum of two squares; Gaussian multiplication gives the
converse and the isometry. Parameters with the same sign and the same set give explicit rational
similarities using the norms of $1+i,1+2i,2+3i,1+4i$. Parameters differing in sign or set are
separated by the real signature or an odd local Hilbert symbol; the symbol at two is evaluated
separately. No table of rational isometry classes is assumed.

Source: Pete L. Clark, [*Quadratic Forms over Global Fields*](http://math.uga.edu/~pete/qforms-global.pdf#page=3),
Corollary 4 and its following exercise, Lemma 7 and Theorem 8, pp. 3–4 (not read; unverified).
The exercise asks for an explicit isometry test; the finite census is a
specialization. -/
public theorem gaussian_norm_pfister_isometry_census :
    let P := Bool × Finset (Fin 4) × Finset (Fin 4)
    let A : Fin 4 → ℕ := ![3, 7, 11, 19]
    let B : Fin 4 → ℕ := ![2, 5, 13, 17]
    let d (t : P) : ℤ :=
      (if t.1 then -1 else 1) * (∏ i ∈ t.2.1, (A i : ℤ)) * (∏ i ∈ t.2.2, (B i : ℤ))
    let iso {F : Type} [Field F] (a b : F) :=
      ∃ M : Matrix (Fin 4) (Fin 4) F,
        M.det ≠ 0 ∧
          M.transpose * Matrix.diagonal ![1, 1, -b, -b] * M =
            Matrix.diagonal ![1, 1, -a, -a]
    Function.Injective d ∧
      (∀ z : ℤ, z.natAbs ∣ 9699690 ↔ ∃ t : P, d t = z) ∧
        Nat.card P = 512 ∧
          Nat.card (Bool × Finset (Fin 4)) = 32 ∧
            (∀ t u : P, iso (d t : ℚ) (d u : ℚ) ↔ t.1 = u.1 ∧ t.2.1 = u.2.1) ∧
              (∀ t : P, Nat.card { u : P // iso (d t : ℚ) (d u : ℚ) } = 16) ∧
                Nat.card { u : P // iso (d u : ℚ) 1 } = 16 ∧
                  ∀ t : P,
                    (iso (d t : ℝ) 1 ↔ t.1 = false) ∧
                      (iso (d t : ℚ_[2]) 1 ↔ Even (t.2.1.card + t.1.toNat)) ∧
                        (∀ (p : ℕ) [Fact p.Prime],
                            p ≠ 2 → (iso (d t : ℚ_[p]) 1 ↔ ∀ i ∈ t.2.1, A i ≠ p)) ∧
                          ∀ (F : Type) [Field F] [CharZero F],
                            iso (d t : F) 1 ↔
                              ∃ v : Fin 4 → F,
                                v ≠ 0 ∧
                                  v 0 ^ 2 + v 1 ^ 2 - (d t : F) * (v 2 ^ 2 + v 3 ^ 2) =
                                    0 := by
  intro P A B d iso; refine ⟨inject, params, ?_, ?_, classify, fiber, ?_, ?_⟩
  · change Nat.card (Bool × Finset (Fin 4) × Finset (Fin 4)) = 512
    rw [Nat.card_prod, Nat.card_prod]
    norm_num [Nat.card_eq_fintype_card, Fintype.card_finset]
  · rw [Nat.card_prod]; norm_num [Nat.card_eq_fintype_card, Fintype.card_finset]
  · let t : tag := (false, ∅, ∅); have v : value t = 1 := by decide
    have eq (x : tag) :
      GaussianPfister.iso (value x : ℚ) 1 ↔
        GaussianPfister.iso (value t : ℚ) (value x : ℚ) :=
      by rw [v, Int.cast_one]; exact ⟨rev, rev⟩
    exact (Nat.card_congr (Equiv.subtypeEquivRight eq)).trans (fiber t)
  · intro t
    have nz (F : Type) [Field F] [CharZero F] : (value t : F) ≠ 0 := by
      exact_mod_cast ne t
    refine
      ⟨(normIff _ (nz ℝ)).trans (realProfile _),
        (normIff _ (nz ℚ_[2])).trans (twoProfile _), fun p _ odd =>
        (normIff _ (nz ℚ_[p])).trans (oddProfile p odd t), ?_⟩
    intro F _ _; rw [show iso (d t : F) 1 ↔ normed (d t : F) from normIff _ (nz _)]
    constructor
    · rintro ⟨x, y, h⟩; refine ⟨![x, y, 1, 0], fun e => one_ne_zero (congrFun e 2), ?_⟩
      dsimp; linear_combination h
    · rintro ⟨v, nv, h⟩; exact isotropic v nv h


end GaussianPfister
