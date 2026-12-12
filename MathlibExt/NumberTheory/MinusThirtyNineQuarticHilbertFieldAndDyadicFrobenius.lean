/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import MathlibExt.NumberTheory.NumberField.HilbertClassField
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

/-!
# The quartic Hilbert class field at discriminant minus thirty-nine
-/

namespace NumberField
open Module Polynomial Ideal IntermediateField
open scoped IntermediateField
open scoped NumberField nonZeroDivisors
private abbrev red (v : ℤ × ℤ × ℤ) :=
  let a := v.1
  let b := v.2.1
  let c := v.2.2
  0 < a ∧ -a ≤ b ∧ b ≤ a ∧ a ≤ c ∧ ((b = -a ∨ a = c) → 0 ≤ b) ∧ b ^ 2 - 4 * a * c = -39

private def forms : Fin 4 → ℤ × ℤ × ℤ :=
  ![(1, 1, 10), (2, -1, 5), (2, 1, 5), (3, 3, 4)]

private lemma formCensus : Nat.card { v // red v } = 4 := by
  let f (i : Fin 4) : { v // red v } := ⟨forms i, (by fin_cases i <;> decide)⟩
  have inj : Function.Injective f := fun i j e =>
    (by decide : ∀ i j : Fin 4, forms i = forms j → i = j) i j (congrArg Subtype.val e)
  have sur : Function.Surjective f := by
    rintro ⟨⟨a, b, c⟩, ha, hl, hu, hc, sign, disc⟩; dsimp at ha hl hu hc sign disc
    have lim : a ≤ 3 := by
      by_contra! big
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ a + b by omega),
        mul_nonneg ha.le (sub_nonneg.mpr hc),
        mul_nonneg (show 0 ≤ a - 4 by omega) (show 0 ≤ a + 4 by omega)]
    have bs : b ^ 2 ≤ 9 := by
      nlinarith [mul_nonneg (show 0 ≤ 3 - b by omega) (show 0 ≤ 3 + b by omega)]
    have cmax : c ≤ 12 := by
      nlinarith [mul_nonneg (show 0 ≤ a - 1 by omega) (show 0 ≤ c by omega)]
    have test :
      ∀ i : Fin 4,
        ∀ j : Fin 7,
          ∀ k : Fin 13,
            red ((i.val : ℤ), (j.val : ℤ) - 3, (k.val : ℤ)) →
              ∃ n, forms n = ((i.val : ℤ), (j.val : ℤ) - 3, (k.val : ℤ)) :=
      by decide +kernel
    let i : Fin 4 := ⟨a.toNat, by omega⟩; let j : Fin 7 := ⟨(b + 3).toNat, by omega⟩
    let k : Fin 13 := ⟨c.toNat, by omega⟩
    have ei : (i.val : ℤ) = a := by dsimp [i]; omega
    have ej : (j.val : ℤ) - 3 = b := by dsimp [j]; omega
    have ek : (k.val : ℤ) = c := by dsimp [k]; omega
    obtain ⟨n, hn⟩ := test i j k (by rw [ei, ej, ek]; exact ⟨ha, hl, hu, hc, sign, disc⟩)
    rw [ei, ej, ek] at hn; exact ⟨n, Subtype.ext hn⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩), Nat.card_fin]

private lemma fourthIdeal {R : Type*} [CommRing R] (a : R) (e : a ^ 2 = 5 * a - 16) :
    (span ({ 2, a } : Set R)) ^ 4 = span { a } := by
  let P := span ({ 2, a } : Set R); have t : (2 : R) ∈ P := subset_span (by simp)
  have u : a ∈ P := subset_span (by simp)
  have t4 : (16 : R) ∈ P ^ 4 := by convert Ideal.pow_mem_pow t 4 using 1; norm_num
  have m : (8 : R) * a ∈ P ^ 4 := by
    change _ ∈ P ^ 3 * P; apply Ideal.mul_mem_mul _ u
    convert Ideal.pow_mem_pow t 3 using 1; norm_num
  have a4 : a ^ 4 ∈ P ^ 4 := Ideal.pow_mem_pow u 4
  have lower : a ∈ P ^ 4 := by
    have z :=
      (P ^ 4).add_mem ((P ^ 4).mul_mem_left (-3) a4)
        ((P ^ 4).add_mem ((P ^ 4).mul_mem_left (-13) m) ((P ^ 4).mul_mem_left (-27) t4))
    convert z using 1; linear_combination (3 * a ^ 2 + 15 * a + 27) * e
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr lower)
  rw [show span ({ 2, a } : Set R) = span { 2 } ⊔ span { a } by
      rw [← Ideal.span_union]
      rfl]
  simp only [pow_succ, pow_zero, one_mul, Ideal.sup_mul, Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton, sup_le_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_span_singleton]
  repeat' apply And.intro
  all_goals
    first
    | (refine ⟨5 - a, ?_⟩; linear_combination e)
    | (refine ⟨8, ?_⟩; ring1)
    | (refine ⟨4 * a, ?_⟩; ring1)
    | (refine ⟨2 * a ^ 2, ?_⟩; ring1)
    | (refine ⟨a ^ 3, ?_⟩; ring1)

variable {K : Type} [Field K] [NumberField K]

private lemma omegaData (rk : finrank ℚ K = 2) (t : K) (ht : t ^ 2 = -39) :
    ∃ w : 𝓞 K,
      (w : K) = (1 + t) / 2 ∧
        w ^ 2 = w - 10 ∧
          (∀ x : 𝓞 K, ∃ m n : ℤ, x = m + n * w) ∧
            ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 10 * b ^ 2 := by
  have sq : Squarefree (-39 : ℤ) := by rw [← Int.squarefree_natAbs]; decide +kernel
  have hr (x : K) : IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ((1 + t) / 2) := by
    change x ∈ integralClosure ℤ K ↔ _
    simpa using
      mem_integralClosure_iff_of_sq_eq rk (m := -39) (by simpa using ht) sq (by decide) x
  let w : 𝓞 K := ⟨(1 + t) / 2, (hr _).mpr ⟨0, 1, by simp⟩⟩
  have hw : w ^ 2 = w - 10 := by
    apply RingOfIntegers.ext
    change ((1 + t) / 2) ^ 2 = (1 + t) / 2 - 10; linear_combination ht / 4
  let v : Fin 2 → 𝓞 K := ![1, w]
  have rep (x : 𝓞 K) : ∃ a b : ℤ, x = a • v 0 + b • v 1 := by
    obtain ⟨a, b, h⟩ := (hr _).mp x.property; refine ⟨a, b, ?_⟩
    change x = a • (1 : 𝓞 K) + b • w; rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
    apply RingOfIntegers.ext; push_cast; exact h
  have sp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _
    obtain ⟨a, b, rfl⟩ := rep x
    exact
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let B := basisOfTopLeSpanOfCardEqFinrank v sp (by simp [RingOfIntegers.rank, rk])
  have bv (i : Fin 2) : B i = v i := by simp [B]
  refine ⟨w, rfl, hw, ?_, ?_⟩
  · intro x; obtain ⟨a, b, h⟩ := rep x; exact ⟨a, b, by simpa [v, zsmul_eq_mul] using h⟩
  intro a b; let x : 𝓞 K := (a : 𝓞 K) + b * w; have hx : x = a + b * w := rfl
  change Algebra.norm ℤ x = _
  have h0 : x * B 0 = a • B 0 + b • B 1 := by simp [bv, v, hx, zsmul_eq_mul]
  have h1 : x * B 1 = (-10 * b) • B 0 + (a + b) • B 1 := by
    simp only [bv, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add, hx]
    linear_combination (b : 𝓞 K) * hw
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, h0, h1, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self_apply]
  norm_num; ring

private lemma trivialPow {R : Type*} [CommRing R] [IsDedekindDomain R] (I : (Ideal R)⁰)
    (n : ℕ) : (ClassGroup.mk0 I) ^ n = 1 ↔ ((I : Ideal R) ^ n).IsPrincipal := by
  rw [← map_pow]; exact ClassGroup.mk0_eq_one_iff (I ^ n).property

private lemma dyadicIdeal (w : 𝓞 K) (hw : w ^ 2 = w - 10)
    (rep : ∀ x : 𝓞 K, ∃ m n : ℤ, x = m + n * w)
    (norm : ∀ a b : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + b * w) = a ^ 2 + a * b + 10 * b ^ 2) :
    let a := 2 + w
    let P := span ({ 2, a } : Set (𝓞 K))
    P ^ 4 = span { a } ∧
      P.absNorm = 2 ∧
        P.IsPrime ∧ ∃ hp : P ∈ (Ideal (𝓞 K))⁰, orderOf (ClassGroup.mk0 ⟨P, hp⟩) = 4 := by
  intro a P; have rel : a ^ 2 = 5 * a - 16 := by dsimp [a]; linear_combination hw
  have pp : P ^ 4 = span { a } := fourthIdeal _ rel
  have na : Algebra.norm ℤ a = 16 := by simpa [a] using norm 2 1
  have sz : P.absNorm = 2 := by
    have e := congrArg Ideal.absNorm pp
    rw [map_pow, absNorm_span_singleton, na] at e
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) (show P.absNorm ^ 4 = 2 ^ 4 from e)
  have n4 : ¬(P ^ 2).IsPrincipal := by
    rintro ⟨x, ep⟩; change P ^ 2 = span { x } at ep; obtain ⟨m, n, hx⟩ := rep x
    have e := congrArg Ideal.absNorm ep
    rw [map_pow, sz, absNorm_span_singleton, hx, norm] at e
    have nn : 0 ≤ m ^ 2 + m * n + 10 * n ^ 2 := by
      nlinarith [sq_nonneg (2 * m + n), sq_nonneg n]
    have small := congrArg (fun t : ℕ => (t : ℤ)) e
    rw [Int.natCast_natAbs, abs_of_nonneg nn] at small; norm_num at small
    have z : n = 0 := by
      by_contra nz
      nlinarith [sq_pos_of_ne_zero nz, sq_nonneg (2 * m + n)]
    subst n; simp only [Int.cast_zero, zero_mul, add_zero] at hx
    have roots : m = 2 ∨ m = -2 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      norm_num at small ⊢; omega
    have e2 : P ^ 2 = span {(2 : 𝓞 K)} := by
      rcases roots with rfl | rfl <;> simpa [hx] using ep
    have ta : a ∈ P := subset_span (by simp); have u := Ideal.pow_mem_pow ta 2
    rw [e2, Ideal.mem_span_singleton] at u; obtain ⟨d, hd⟩ := u
    have dv : (2 : 𝓞 K) ∣ a := ⟨d - 2 * a + 8, by linear_combination hd - rel⟩
    have le : P ≤ span {(2 : 𝓞 K)} := by
      apply Ideal.span_le.mpr; intro v hv
      rcases hv with h | h
      · exact h ▸ Ideal.subset_span (by simp)
      · exact (Set.mem_singleton_iff.mp h) ▸ Ideal.mem_span_singleton.mpr dv
    have same : P = span {(2 : 𝓞 K)} :=
      le_antisymm le ((Ideal.span_singleton_le_iff_mem _).mpr (subset_span (by simp)))
    rw [same, absNorm_span_singleton] at sz; have d := norm 2 0; norm_num at d
    rw [d] at sz; contradiction
  have prime : P.IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by change Nat.Prime P.absNorm; rw [sz]; decide)
  have hp : P ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (by intro z; rw [z, map_zero] at sz; contradiction)
  let I : (Ideal (𝓞 K))⁰ := ⟨P, hp⟩; let z := ClassGroup.mk0 I
  have zero : z ^ 4 = 1 := by
    rw [show z ^ 4 = ClassGroup.mk0 (I ^ 4) from (map_pow ..).symm,
      ClassGroup.mk0_eq_one_iff]
    change (P ^ 4).IsPrincipal; rw [pp]; exact ⟨a, rfl⟩
  have nz : z ^ 2 ≠ 1 := fun he => n4 ((trivialPow I 2).mp he)
  have dv := orderOf_dvd_of_pow_eq_one zero
  have nd : ¬orderOf z ∣ 2 := fun v => nz (orderOf_dvd_iff_pow_eq_one.mp v)
  exact
    ⟨pp, sz, prime, hp, by
      change orderOf z = 4
      have h := Nat.le_of_dvd (by decide : 0 < 4) dv
      interval_cases orderOf z <;> norm_num at *⟩

private abbrev F {R : Type*} [CommRing R] (x : R) :=
  x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x + 1

private abbrev quad {L : Type*} [Field L] (a b : L) :=
  (a ^ 2 - b ^ 2) * a * b / 4

private def labels {L : Type*} [Field L] (a b : L) : Fin 4 → L :=
  ![a, b, -a, -b]

private lemma radical {L : Type*} [Field L] [CharZero L] {w a b : L} (hw : w ^ 2 = -3)
    (ea : a ^ 2 = -1 - 2 * w) (eb : b ^ 2 = -1 + 2 * w) :
    (a * b) ^ 2 = 13 ∧
      (quad a b) ^ 2 = -39 ∧
        Function.Injective (labels a b) ∧
          ∀ x : L, F x = 0 ↔ ∃ i : Fin 4, 2 * x + 1 = labels a b i := by
  have prod : (a * b) ^ 2 = 13 := by rw [mul_pow, ea, eb]; linear_combination -4 * hw
  have diff : a ^ 2 - b ^ 2 = -4 * w := by rw [ea, eb]; ring
  have nz : a * b ≠ 0 := by intro z; rw [z] at prod; norm_num at prod
  have wn : w ≠ 0 := by intro z; rw [z] at hw; norm_num at hw
  have neq : a ^ 2 ≠ b ^ 2 := by
    intro e; rw [e, sub_self] at diff
    exact wn (by linear_combination diff / 4)
  have an := left_ne_zero_of_mul nz; have bn := right_ne_zero_of_mul nz
  have neg (v : L) (nv : v ≠ 0) : v ≠ -v := fun e => nv (by linear_combination e / 2)
  have ab : a ≠ b := fun e => neq (congrArg (fun t : L => t ^ 2) e)
  have mab : a ≠ -b := by intro h; apply neq; rw [h, even_two.neg_pow]
  have inj : Function.Injective (labels a b) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [labels] at h ⊢ <;> grind
  refine ⟨prod, ?_, inj, ?_⟩
  · dsimp [quad]
    rw [diff, show -4 * w * a * b / 4 = -w * (a * b) by ring, mul_pow, even_two.neg_pow,
      hw, prod]
    norm_num
  intro x
  have eq : ((2 * x + 1) ^ 2 - a ^ 2) * ((2 * x + 1) ^ 2 - b ^ 2) = 16 * F x := by
    rw [ea, eb]; dsimp [F]; linear_combination -4 * hw
  have t : (16 * F x = 0) ↔ F x = 0 := by rw [mul_eq_zero]; norm_num
  rw [← t, ← eq, mul_eq_zero, sub_eq_zero, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_sq_iff_eq_or_eq_neg]
  simp [Fin.exists_fin_succ, labels]; tauto

private abbrev Dih :=
  DihedralGroup 4

private def move : Dih → Fin 4 → Fin 4
  | .r k, i => (Fin.ofNat 4 k.val) + i
  | .sr k, i => -(i + (Fin.ofNat 4 k.val))

private def action : Dih →* Equiv.Perm (Fin 4)
    where
  toFun
    g :=
    { toFun := move g, invFun := move g⁻¹,
      left_inv := fun i =>
        (by decide +kernel : ∀ g : Dih, ∀ i, move g⁻¹ (move g i) = i) g i,
      right_inv := fun i =>
        (by decide +kernel : ∀ g : Dih, ∀ i, move g (move g⁻¹ i) = i) g i }
  map_one' := Equiv.ext (by decide : ∀ i, move 1 i = i)
  map_mul' g
    f :=
    Equiv.ext
      ((by decide +kernel : ∀ g f : Dih, ∀ i, move (g * f) i = move g (move f i)) g f)

private lemma moveInj : Function.Injective action := by
  intro a b h
  exact
    (by decide +kernel : ∀ a b : Dih, move a 0 = move b 0 → move a 1 = move b 1 → a = b) _
      _ (congrArg (fun p : Equiv.Perm (Fin 4) => p 0) h)
      (congrArg (fun p : Equiv.Perm (Fin 4) => p 1) h)

private lemma squareImage {L : Type} [Field L] [NumberField L] {w a b : L}
    (hw : w ^ 2 = -3) (ea : a ^ 2 = -1 - 2 * w) (eb : b ^ 2 = -1 + 2 * w)
    (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin 4)) (faith : Function.Injective ρ)
    (perm : ∀ σ i, σ (labels a b i) = labels a b (ρ σ i)) (frob2 : ∃ σ, (ρ σ) ^ 2 ≠ 1)
    (frob7 : ∃ σ, ρ σ ≠ 1 ∧ ∃ i, ρ σ i = i) :
    ∃ E : (L ≃ₐ[ℚ] L) ≃* Dih,
      (∀ σ i, σ (labels a b i) = labels a b (move (E σ) i)) ∧
        ∀ σ, σ (quad a b) = quad a b ↔ ∃ j, E σ = DihedralGroup.r j := by
  classical
  have ⟨_, qs, inj, _⟩ := radical hw ea eb
  have qn : quad a b ≠ 0 := by intro z; rw [z] at qs; norm_num at qs
  have opp (i : Fin 4) : labels a b (i + 2) = -labels a b i := by
    fin_cases i <;> simp [labels]
  have mem (σ : L ≃ₐ[ℚ] L) : ∃ g, action g = ρ σ := by
    apply
      (by decide +kernel :
          ∀ p : Equiv.Perm (Fin 4),
            p 2 = p 0 + 2 → p 3 = p 1 + 2 → ∃ g : Dih, action g = p)
        (ρ σ)
    all_goals apply inj; rw [opp, ← perm, ← perm]; simp [labels]
  choose code hc using mem
  let f : (L ≃ₐ[ℚ] L) →* Dih :=
    { toFun := code, map_one' := moveInj (by rw [hc, map_one, map_one]),
      map_mul' := fun s t => moveInj (by rw [map_mul, hc, hc, hc, map_mul]) }
  have eq (g) : action (f g) = ρ g := hc g
  have one (x y) : f x = f y → x = y := fun h => faith (by rw [← eq, ← eq, h])
  obtain ⟨r, hr⟩ := frob2; obtain ⟨s, hs, i, hi⟩ := frob7
  have r2 : (f r) ^ 2 ≠ 1 := by intro h; apply hr; rw [← eq, ← map_pow, h, map_one]
  have s1 : f s ≠ 1 := by intro h; apply hs; rw [← eq, h, map_one]
  have fixed : move (f s) i = i := by change action (f s) i = i; rwa [eq]
  have sur : Function.Surjective f := by
    intro d
    have cert :
      ∀ r s : Dih,
        r ^ 2 ≠ 1 →
          s ≠ 1 →
            (∃ i, move s i = i) →
              ∀ d : Dih, ∃ k : Fin 4, ∃ l : Fin 2, r ^ k.val * s ^ l.val = d :=
      by decide +kernel
    obtain ⟨k, l, h⟩ := cert _ _ r2 s1 ⟨i, fixed⟩ d
    exact ⟨r ^ k.val * s ^ l.val, by rwa [map_mul, map_pow, map_pow]⟩
  let E := MulEquiv.ofBijective f ⟨one, sur⟩
  have em (σ) (i) : σ (labels a b i) = labels a b (move (E σ) i) := by
    rw [perm]
    change labels a b (ρ σ i) = labels a b (action (f σ) i); rw [eq]
  refine ⟨E, em, ?_⟩; intro σ
  have p : σ (quad a b) = quad (labels a b (move (E σ) 0)) (labels a b (move (E σ) 1)) := by
    have h0 := em σ 0; have h1 := em σ 1; change σ a = _ at h0; change σ b = _ at h1
    simp only [quad, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h0, h1]
  rcases h : E σ with k | k
  · refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ?_⟩; rw [h] at p; refine p.trans ?_; fin_cases k
    · change quad a b = quad a b; rfl
    · change quad b (-a) = quad a b; dsimp [quad]; ring
    · change quad (-a) (-b) = quad a b; dsimp [quad]; ring
    · change quad (-b) a = quad a b; dsimp [quad]; ring
  · have minus : σ (quad a b) = -quad a b := by
      rw [h] at p; refine p.trans ?_; fin_cases k
      · change quad a (-b) = -quad a b; dsimp [quad]; ring
      · change quad (-b) (-a) = -quad a b; dsimp [quad]; ring
      · change quad (-a) b = -quad a b; dsimp [quad]; ring
      · change quad b a = -quad a b; dsimp [quad]; ring
    constructor
    · intro z; exact False.elim (qn (by linear_combination (minus - z) / 2))
    · rintro ⟨_, h⟩; cases h

private noncomputable abbrev fpol (R : Type*) [CommRing R] : R[X] :=
  X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 1

private lemma atTwo : Irreducible (fpol (ZMod 2)) := by
  let x : (ZMod 2)[X] := X; let f := x ^ 4 + x + 1
  have ch : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  change Irreducible (x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x + 1)
  rw [ch, zero_mul, zero_mul, add_zero, add_zero]; change Irreducible f
  have dg : f.natDegree = 4 := by dsimp [f, x]; compute_degree!
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by omega), dg,
    Nat.card_zmod]
  constructor
  · refine ⟨x ^ 12 + x ^ 9 + x ^ 8 + x ^ 6 + x ^ 4 + x ^ 3 + x ^ 2 + x, ?_⟩
    change x ^ 16 - x = f * _; dsimp [f]
    linear_combination
      -(x ^ 13 + x ^ 12 + x ^ 10 + x ^ 9 + x ^ 8 + x ^ 7 + x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 +
              x ^ 2 +
            x) *
        ch
  · intro m hm hn
    have cases : m = 1 ∨ m = 2 := by
      have le := Nat.le_of_dvd (by decide : 0 < 4) hm
      interval_cases m <;> norm_num at *
    have c : IsCoprime f (x ^ 4 - x) := ⟨1, -1, by dsimp [f]; linear_combination x * ch⟩
    rcases cases with rfl | rfl
    · exact
        c.of_isCoprime_of_dvd_right
          ⟨x ^ 2 + x + 1, by change x ^ 4 - x = (x ^ 2 - x) * (x ^ 2 + x + 1); ring⟩
    · exact c

private instance hilbertQuarticSevenPrime : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

private lemma atSeven :
    (fpol (ZMod 7)) = (X - 1) * (X - 5) * (X ^ 2 + X + 3) ∧
      Irreducible (X ^ 2 + X + 3 : (ZMod 7)[X]) := by
  have ch : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
  refine ⟨by dsimp [fpol]; linear_combination (X ^ 3 + 2 * X - 2) * ch, ?_⟩
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [show (X ^ 2 + X + 3 : (ZMod 7)[X]).natDegree = 2 by compute_degree!]; decide
  · intro t r; change _ = 0 at r; simp only [eval_add, eval_pow, eval_X, eval_ofNat] at r
    exact (by decide : ∀ x : ZMod 7, x ^ 2 + x + 3 ≠ 0) t r

private lemma noInertia (k : Type*) [Field k] (v : Fin 4 → k)
    (neg : ∀ j, v (j + 2) = -1 - v j) (trace : (2 * v 0 + 1) ^ 2 + (2 * v 1 + 1) ^ 2 = -2)
    (j : ZMod 4) (fixed : ∀ i, v (move (.r j) i) = v i) : j = 0 := by
  have kill (h : ∀ i : Fin 4, v (i + 2) = v i) : False := by
    have eq (i : Fin 4) : (2 : k) * v i + 1 = 0 := by linear_combination -(h i) + (neg i)
    rw [eq, eq, zero_pow (by decide : 2 ≠ 0), add_zero] at trace
    have two : (2 : k) = 0 := by linear_combination trace
    have z := eq 0; rw [two, zero_mul, zero_add] at z; exact one_ne_zero z
  by_contra ne; apply kill
  have cases : j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ j : ZMod 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3) j ne
  rcases cases with rfl | rfl | rfl
  · intro i
    have h : move (.r 1) (move (.r 1) i) = i + 2 :=
      (by decide : ∀ i : Fin 4, move (.r 1) (move (.r 1) i) = i + 2) i
    rw [← h, fixed, fixed]
  · intro i; rw [← (by decide : ∀ i : Fin 4, move (.r 2) i = i + 2) i, fixed]
  · intro i
    have h : move (.r 3) (move (.r 3) i) = i + 2 :=
      (by decide : ∀ i : Fin 4, move (.r 3) (move (.r 3) i) = i + 2) i
    rw [← h, fixed, fixed]

private lemma quadDegree {L : Type*} [Field L] [CharZero L] (t : L) (e : t ^ 2 = -39) :
    finrank ℚ ℚ⟮t⟯ = 2 := by
  let f : ℚ[X] := X ^ 2 - C (-39); have mon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have irr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two
      (by intro v hv; nlinarith [sq_nonneg v])
  have root : aeval t f = 0 := by simp [f, e]
  rw [adjoin.finrank (show _root_.IsIntegral ℚ t from ⟨f, mon, root⟩), ←
    minpoly.eq_of_irreducible_of_monic irr root mon]
  exact natDegree_X_pow_sub_C _

private lemma fixOne {L : Type*} [Field L] [Algebra ℚ L] (t : L) (σ : L ≃ₐ[ℚ] L) :
    σ ∈ ℚ⟮t⟯.fixingSubgroup ↔ σ t = t := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro h; exact h _ (subset_adjoin _ _ (Set.mem_singleton _))
  · intro h x hx
    apply adjoin_induction (F := ℚ) (motive := fun x _ => σ x = x) _ _ _ _ _ hx
    · rintro y (rfl : y = t); exact h
    · exact σ.commutes
    · intro x y _ _ ex ey; rw [map_add, ex, ey]
    · intro x _ ex; rw [map_inv₀, ex]
    · intro x y _ _ ex ey; rw [map_mul, ex, ey]

private lemma cyclicLayer {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (q : L)
    (sq : q ^ 2 = -39) (E : (L ≃ₐ[ℚ] L) ≃* Dih)
    (fix : ∀ σ, σ q = q ↔ ∃ j, E σ = DihedralGroup.r j) :
    let K := ℚ⟮q⟯
    finrank K L = 4 ∧ IsCyclic (L ≃ₐ[K] L) ∧ IsAbelianGalois K L := by
  intro K
  have sz : finrank ℚ L = 8 :=
    (IsGalois.card_aut_eq_finrank ℚ L).symm.trans
      ((Nat.card_congr E.toEquiv).trans (DihedralGroup.nat_card (n := 4)))
  have two : finrank ℚ K = 2 := quadDegree _ sq
  have mult := Module.finrank_mul_finrank ℚ K L; rw [sz, two] at mult
  have four : finrank K L = 4 := by omega
  let t := E.symm (DihedralGroup.r 1)
  have mem : t ∈ K.fixingSubgroup :=
    (fixOne q _).mpr ((fix t).mpr ⟨1, E.apply_symm_apply _⟩)
  let z : K.fixingSubgroup := ⟨t, mem⟩; let g := K.fixingSubgroupEquiv z
  have ord : orderOf g = 4 := by
    change orderOf (K.fixingSubgroupEquiv z) = 4
    rw [MulEquiv.orderOf_eq, ← Subgroup.orderOf_coe]; change orderOf (E.symm (.r 1)) = 4
    rw [MulEquiv.orderOf_eq, DihedralGroup.orderOf_r_one]
  let _hilbertQuarticRelativeGalois : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let _hilbertQuarticCyclic : IsCyclic (L ≃ₐ[K] L) :=
    isCyclic_of_orderOf_eq_card g
      (ord.trans ((IsGalois.card_aut_eq_finrank K L).trans four).symm)
  exact ⟨four, inferInstance, IsAbelianGalois.of_isCyclic K L⟩

private lemma integralRoots {L : Type} [Field L] [NumberField L] {a b w : L}
    (hw : w ^ 2 = -3) (ea : a ^ 2 = -1 - 2 * w) (eb : b ^ 2 = -1 + 2 * w) :
    ∃ r : Fin 4 → 𝓞 L,
      (∀ i, 2 * (r i : L) + 1 = labels a b i) ∧
        (∀ i, r (i + 2) = -1 - r i) ∧ (2 * r 0 + 1) ^ 2 + (2 * r 1 + 1) ^ 2 = -2 := by
  let z (i : Fin 4) : L := (labels a b i - 1) / 2
  have eq (i) : 2 * z i + 1 = labels a b i := by dsimp [z]; ring
  have ir (i) : IsIntegral ℤ (z i) := by
    refine ⟨fpol ℤ, by dsimp [fpol]; monicity!, ?_⟩
    change aeval (z i) (fpol ℤ) = 0
    have h := ((radical hw ea eb).2.2.2 (z i)).mpr ⟨i, eq i⟩
    simpa only [fpol, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one, F] using h
  let r (i : Fin 4) : 𝓞 L := ⟨z i, ir i⟩; refine ⟨r, eq, ?_, ?_⟩
  · intro i; apply RingOfIntegers.ext; change z (i + 2) = -1 - z i
    have n : labels a b (i + 2) = -labels a b i := by fin_cases i <;> simp [labels]
    dsimp [z]; rw [n]; ring
  · apply RingOfIntegers.ext; change (2 * z 0 + 1) ^ 2 + (2 * z 1 + 1) ^ 2 = -2
    rw [eq, eq]; change a ^ 2 + b ^ 2 = -2; linear_combination ea + eb

private lemma residuesUnram {L : Type} [Field L] [NumberField L] (a b : L)
    (r : Fin 4 → 𝓞 L) (r0 : ∀ i, 2 * (r i : L) + 1 = labels a b i)
    (opp : ∀ i, r (i + 2) = -1 - r i) (tr : (2 * r 0 + 1) ^ 2 + (2 * r 1 + 1) ^ 2 = -2)
    (E : (L ≃ₐ[ℚ] L) ≃* Dih) (moves : ∀ σ i, σ (labels a b i) = labels a b (move (E σ) i))
    (fix : ∀ σ, σ (quad a b) = quad a b ↔ ∃ j, E σ = .r j) (k : Type) [Field k]
    (redn : 𝓞 L →+* k) (σ : L ≃ₐ[ℚ] L) (hq : σ (quad a b) = quad a b)
    (inert : ∀ (x y : 𝓞 L), σ (x : L) = (y : L) → redn x = redn y) : σ = 1 := by
  obtain ⟨j, ej⟩ := (fix σ).mp hq
  have z : j = 0 := by
    apply
      noInertia k (fun i => redn (r i)) (fun i => by rw [opp, map_sub, map_neg, map_one])
        (by
          simpa only [map_add, map_pow, map_mul, map_neg, map_ofNat, map_one] using
            congrArg redn tr)
        j
    intro i; apply Eq.symm; apply inert; have e := congrArg σ (r0 i)
    rw [map_add, map_mul, map_ofNat, map_one, moves, ej, ← r0] at e
    linear_combination e / 2
  apply E.injective; rw [ej, z, DihedralGroup.r_zero, map_one]

private lemma composite {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (a b : L)
    (inj : Function.Injective (labels a b)) (E : (L ≃ₐ[ℚ] L) ≃* Dih)
    (moves : ∀ σ i, σ (labels a b i) = labels a b (move (E σ) i))
    (fix : ∀ σ, σ (quad a b) = quad a b ↔ ∃ j, E σ = .r j) :
    let K := ℚ⟮quad a b⟯
    IntermediateField.adjoin K {((a - 1) / 2)} = ⊤ := by
  intro K; let T := IntermediateField.adjoin K {((a - 1) / 2)}
  let _hilbertQuarticTowerGalois : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  suffices groups : T.fixingSubgroup = (⊤ : IntermediateField K L).fixingSubgroup by
    exact
      (IsGalois.fixedField_fixingSubgroup T).symm.trans
        ((congrArg IntermediateField.fixedField groups).trans
          (IsGalois.fixedField_fixingSubgroup _))
  rw [IntermediateField.fixingSubgroup_top]; apply bot_unique; intro σ h; change σ = 1
  let τ := σ.restrictScalars ℚ
  have hq : τ (quad a b) = quad a b :=
    σ.commutes ⟨quad a b, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  obtain ⟨j, hj⟩ := (fix τ).mp hq
  have eq : τ ((a - 1) / 2) = (a - 1) / 2 :=
    (IntermediateField.mem_fixingSubgroup_iff T σ).mp h _
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
  have z := moves τ 0; change τ a = _ at z
  rw [map_div₀, map_sub, map_one, map_ofNat] at eq
  have za : τ a = a := by linear_combination 2 * eq
  have val : move (.r j) 0 = 0 := inj (by rw [← hj, ← z, za]; rfl)
  have j0 : j = 0 := (by decide : ∀ j : ZMod 4, move (.r j) 0 = 0 → j = 0) j val
  apply AlgEquiv.restrictScalars_injective ℚ; change τ = 1; apply E.injective
  rw [hj, j0, DihedralGroup.r_zero, map_one]

/-- **The quartic Hilbert class field of discriminant minus thirty-nine.** Split
$x^4+2x^3+2x^2+x+1$ by adjoining the square roots $a,b$ of $-1-2\sqrt{-3}$ and
$-1+2\sqrt{-3}$. Their product squares to thirteen. The splitting field has
dihedral group of order eight; the rotations fix the quadratic field of
discriminant $-39$, generated by $(a^2-b^2)ab/4$. Over this field a single
quartic root already generates the cyclic quartic extension. The Frobenius at
two generates it. Use the faithful action on the four roots and the Frobenius factorization rule at
two and seven: the respective residue degrees are four and $1,1,2$. The residue factorizations are
proved here.

For the class field identification use the correspondence between proper ideal
classes and reduced positive forms, the inertia criterion by reduction of
integral elements, the absence of real places for an imaginary quadratic base,
and the Hilbert class field degree and maximality theorem. No nonidentity
rotation can fix all four reduced roots, even in residue characteristic two.
There are four reduced forms. Writing $\omega=(1+\sqrt{-39})/2$, the prime
$(2,2+\omega)$ has fourth power generated by $2+\omega$ and its class has order
four. Thus the everywhere unramified cyclic quartic is the full Hilbert field.

Source: Kiran S. Kedlaya, [*Notes on class field theory*](https://kskedlaya.org/cft/sec_hilbert.html#exer-cyclic-4-hilbert-over-quadratic),
§2.1, Exercise 10, and Theorem 2.1.3. The dyadic generator and the calculation
with integral root differences refine the exercise. -/
public theorem minus_thirty_nine_quartic_hilbert_field_and_dyadic_frobenius (L : Type)
    [Field L] [NumberField L] [IsGalois ℚ L] (w a b : L) (hw : w ^ 2 = -3)
    (ha : a ^ 2 = -1 - 2 * w) (hb : b ^ 2 = -1 + 2 * w) :
    let l : Fin 4 → L := ![a, b, -a, -b]
    let q := (a ^ 2 - b ^ 2) * a * b / 4
    let K := ℚ⟮q⟯
    let f (R : Type) [CommRing R] : R[X] := X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + X + 1
    let forms :=
      { v : ℤ × ℤ × ℤ //
        let A := v.1
        let B := v.2.1
        let C := v.2.2
        0 < A ∧
          -A ≤ B ∧ B ≤ A ∧ A ≤ C ∧ ((B = -A ∨ A = C) → 0 ≤ B) ∧ B ^ 2 - 4 * A * C = -39 }
    (a * b) ^ 2 = 13 ∧
      q ^ 2 = -39 ∧
        (∀ x : L, x ^ 4 + 2 * x ^ 3 + 2 * x ^ 2 + x + 1 = 0 ↔ ∃ i, 2 * x + 1 = l i) ∧
          Nat.card forms = 4 ∧
            Irreducible (f (ZMod 2)) ∧
              f (ZMod 7) = (X - 1) * (X - 5) * (X ^ 2 + X + 3) ∧
                Irreducible (X ^ 2 + X + 3 : (ZMod 7)[X]) ∧
                  ∀ (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm (Fin 4)),
                    Function.Injective ρ →
                      (∀ σ i, σ (l i) = l (ρ σ i)) →
                        ∀ F₂ : L ≃ₐ[ℚ] L,
                          (Irreducible (f (ZMod 2)) → (ρ F₂) ^ 2 ≠ 1) →
                            ((f (ZMod 7) = (X - 1) * (X - 5) * (X ^ 2 + X + 3) ∧
                                  Irreducible (X ^ 2 + X + 3 : (ZMod 7)[X])) →
                                ∃ σ, ρ σ ≠ 1 ∧ ∃ i, ρ σ i = i) →
                              Nonempty ((L ≃ₐ[ℚ] L) ≃* DihedralGroup 4) ∧
                                finrank K L = 4 ∧
                                  IsCyclic (L ≃ₐ[K] L) ∧
                                    IntermediateField.adjoin K {((a - 1) / 2)} = ⊤ ∧
                                      F₂ q = q ∧
                                        orderOf F₂ = 4 ∧
                                          (∃ u : 𝓞 K,
                                              ((u : K) : L) = (1 + q) / 2 ∧
                                                let P := span ({2, 2 + u} : Set (𝓞 K))
                                                P ^ 4 = span {2 + u} ∧
                                                  P.absNorm = 2 ∧
                                                    P.IsPrime ∧
                                                      ∃ h : P ∈ (Ideal (𝓞 K))⁰,
                                                        orderOf (ClassGroup.mk0 ⟨P, h⟩) =
                                                          4) ∧
                                            (∀ (k : Type) [Field k] (π : 𝓞 L →+* k)
                                                (σ : L ≃ₐ[ℚ] L),
                                                σ q = q →
                                                  (∀ x y : 𝓞 L,
                                                      σ (x : L) = (y : L) → π x = π y) →
                                                    σ = 1) ∧
                                              (classNumber K = Nat.card forms →
                                                (∀ P :
                                                    IsDedekindDomain.HeightOneSpectrum
                                                      (𝓞 K),
                                                    (∀ (k : Type) [Field k]
                                                        (π : 𝓞 L →+* k) (σ : L ≃ₐ[ℚ] L),
                                                        σ q = q →
                                                          (∀ x y : 𝓞 L,
                                                              σ (x : L) = (y : L) →
                                                                π x = π y) →
                                                            σ = 1) →
                                                      Algebra.IsUnramifiedIn (𝓞 L)
                                                        P.asIdeal) →
                                                  IsUnramifiedAtInfinitePlaces K L →
                                                    (IsAbelianGalois K L →
                                                        (∀ P :
                                                            IsDedekindDomain.HeightOneSpectrum
                                                              (𝓞 K),
                                                            Algebra.IsUnramifiedIn (𝓞 L)
                                                              P.asIdeal) →
                                                          IsUnramifiedAtInfinitePlaces K
                                                              L →
                                                            finrank K L = classNumber K →
                                                              IsHilbertClassField K L) →
                                                      IsHilbertClassField K L) := by
  intro l q K f forms; obtain ⟨prod, qs, inj, roots⟩ := radical hw ha hb
  refine ⟨prod, qs, roots, formCensus, atTwo, atSeven.1, atSeven.2, ?_⟩
  intro ρ faithful actionOn F₂ at2 at7; have n := (at2 atTwo)
  obtain ⟨E, moves, fix⟩ :=
    squareImage hw ha hb ρ faithful actionOn ⟨F₂, n⟩ (at7 atSeven)
  obtain ⟨degree, cyc, ab⟩ := cyclicLayer q qs E fix
  have ne : (E F₂) ^ 2 ≠ 1 := by
    intro z; apply n; have p : F₂ ^ 2 = 1 := E.injective (by rwa [map_pow, map_one])
    rw [← map_pow, p, map_one]
  have elem : ∀ d : Dih, d ^ 2 ≠ 1 → (∃ j, d = .r j) ∧ d ^ 4 = 1 := (by decide +kernel)
  obtain ⟨rot, pow⟩ := elem _ ne
  have ord : orderOf (E F₂) = 4 := by
    have dv := orderOf_dvd_of_pow_eq_one pow
    have nd : ¬orderOf (E F₂) ∣ 2 := fun h => ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have le := Nat.le_of_dvd (by decide : 0 < 4) dv
    interval_cases orderOf (E F₂) <;> norm_num at *
  let t : K := ⟨q, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have ts : t ^ 2 = -39 := Subtype.ext qs
  obtain ⟨u, eu, hu, repr, norm⟩ := omegaData (quadDegree q qs) t ts
  obtain ⟨r, er, op, trace⟩ := integralRoots hw ha hb
  have all := residuesUnram a b r er op trace E moves fix
  refine
    ⟨⟨E⟩, degree, cyc, composite a b inj E moves fix, (fix F₂).mpr rot,
      (E.orderOf_eq F₂).symm.trans ord, ⟨u, ?_, dyadicIdeal u hu repr norm⟩, all, ?_⟩
  · have eq := congrArg (fun z : K => (z : L)) eu; push_cast at eq; exact eq
  · intro class_eq criterion inf hcf; apply hcf ab (fun P => criterion P all) inf
    rw [degree, class_eq]; exact formCensus.symm


end NumberField
