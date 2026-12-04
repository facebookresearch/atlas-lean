/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.MvPolynomial.TruncatedTotalDegree
meta import Mathlib.Tactic.NormNum

/-!
# Tests for polynomials truncated in total degree

The examples separate the truncation by total degree from the truncation of each variable (the
mixed product `X 0 * X 1` vanishes in order `1` but not in order `2`), show that the order-change
maps forget exactly the terms above the lower order, check that the nilpotence bound is sharp, that
over `ℤ` a unit needs an invertible augmentation (a nonzero one is not enough), that the order
additivity fails over `ZMod 4`, the rank-zero case, both directions of the universal property, the
inverse of the canonical representatives, coordinate projections, and the surjectivity criterion
with a redundant generator.
-/

open MvPolynomial hiding X
open MvPolynomial.TruncatedTotalDegree

namespace MathlibExtTest.RingTheory.MvPolynomial.TruncatedTotalDegree

universe u v

section Generic

variable {σ : Type u} {R : Type v} [CommRing R] (k : ℕ)

example : Module.Free R (TruncatedTotalDegree σ R k) := inferInstance

example [Finite σ] : Module.Finite R (TruncatedTotalDegree σ R k) := inferInstance

example (i : σ) : (X i : TruncatedTotalDegree σ R k) ^ (k + 1) = 0 := X_pow_succ i

example (p : MvPolynomial σ R) :
    augmentation (mk k p) = constantCoeff p := augmentation_mk p

example : RingHom.ker (augmentation (σ := σ) (R := R) (k := k)) ^ (k + 1) = ⊥ :=
  ker_augmentation_pow_succ

example (p : MvPolynomial σ R) : constantCoeff p = 0 ↔ p ∈ idealOfVars σ R := by
  rw [← RingHom.mem_ker, ker_constantCoeff]

example (n : ℕ) (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ^ n ↔ (n : ℕ∞) ≤ (p : MvPowerSeries σ R).order :=
  mem_pow_idealOfVars_iff_le_order n p

example {A : Type*} [CommRing A] [Algebra R A] (a : σ → A) (n : ℕ) :
    idealOfVars σ R ^ n ≤ RingHom.ker (aeval a) ↔ Ideal.span (Set.range a) ^ n = ⊥ :=
  pow_idealOfVars_le_ker_aeval_iff a n

example (p q : MvPolynomial σ R) :
    mk k p = mk k q ↔ ∀ d : σ →₀ ℕ, d.degree ≤ k → p.coeff d = q.coeff d :=
  mk_eq_mk_iff p q

example {A : Type*} [CommRing A] [Algebra R A] (a : σ → A)
    (ha : Ideal.span (Set.range a) ^ (k + 1) = ⊥) :
    (lift (R := R) a ha).comp (mk k) = aeval a := lift_comp_mk

example {A : Type*} [CommRing A] [Algebra R A] (a : σ → A)
    (ha : Ideal.span (Set.range a) ^ (k + 1) = ⊥) :
    liftEquiv R A k ⟨a, ha⟩ = lift a ha := liftEquiv_apply _

example [Finite σ] (p : MvPolynomial σ R) :
    mk k (MvPowerSeries.truncTotal (k + 1) (p : MvPowerSeries σ R)) = mk k p :=
  mk_truncTotal_coe p

/-- With no variables the augmentation is injective. -/
example [IsEmpty σ] : RingHom.ker (augmentation (σ := σ) (R := R) (k := k)) = ⊥ := by
  rw [ker_augmentation, Set.range_eq_empty, Ideal.span_empty]

end Generic

/-- `X 0 ^ 2 + X 0` in two variables. -/
noncomputable abbrev p₀ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0

/-- In order `1` the mixed product vanishes: total-degree truncation. -/
example : (X 0 * X 1 : TruncatedTotalDegree (Fin 2) ℤ 1) = 0 := X_mul_X_eq_zero 0 1

/-- In order `2` the mixed product survives. -/
example : (X 0 * X 1 : TruncatedTotalDegree (Fin 2) ℤ 2) ≠ 0 := X_mul_X_ne_zero le_rfl 0 1

/-- The class of `monomial d r` vanishes exactly above the order or for `r = 0`. -/
example : mk 2 (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (5 : ℤ)) ≠ 0 ∧
    mk 1 (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (5 : ℤ)) = 0 := by
  rw [Ne, mk_monomial_eq_zero_iff, mk_monomial_eq_zero_iff, map_add, Finsupp.degree_single,
    Finsupp.degree_single]
  norm_num

/-- The homogeneous cubic `X 0 ^ 2 * X 1 + X 1 ^ 3` vanishes in order `2`. -/
example : mk 2 (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 3 :
    MvPolynomial (Fin 2) ℤ) = 0 := by
  refine mk_eq_zero_of_isHomogeneous (m := 3) ?_ (by norm_num)
  exact ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℤ 1)).add (isHomogeneous_X_pow 1 3)

/-- In order `1` a single variable survives. -/
example : (X 0 : TruncatedTotalDegree (Fin 2) ℤ 1) ≠ 0 := by
  simpa using X_pow_ne_zero (R := ℤ) (k := 1) (0 : Fin 2) (d := 1) le_rfl

/-- The order-change map from order `2` to order `1` kills the mixed product. -/
example : truncate (σ := Fin 2) (R := ℤ) (by norm_num : 1 ≤ 2) (X 0 * X 1) = 0 := by
  rw [map_mul, truncate_X, truncate_X, X_mul_X_eq_zero]

example (p : MvPolynomial (Fin 2) ℤ) : truncate (σ := Fin 2) (R := ℤ) (by norm_num : 1 ≤ 2)
    (mk 2 p) = mk 1 p := truncate_mk _ p

example : truncate (σ := Fin 2) (R := ℤ) (by norm_num : 1 ≤ 3) =
    (truncate (by norm_num : 1 ≤ 2)).comp (truncate (by norm_num : 2 ≤ 3)) :=
  (truncate_comp_truncate _ _).symm

example : (truncate (σ := Fin 2) (R := ℤ) (le_refl 2)) (X 0 * X 1) = X 0 * X 1 := by
  rw [truncate_refl, AlgHom.id_apply]

example : Function.Surjective (truncate (σ := Fin 2) (R := ℤ) (by norm_num : 1 ≤ 2)) :=
  truncate_surjective _

/-- The nilpotence bound is sharp: in order `3`, `X 0 ^ 3 ≠ 0` while `X 0 ^ 4 = 0`. -/
example : (X 0 : TruncatedTotalDegree (Fin 1) ℚ 3) ^ 3 ≠ 0 ∧
    (X 0 : TruncatedTotalDegree (Fin 1) ℚ 3) ^ 4 = 0 :=
  ⟨X_pow_ne_zero 0 le_rfl, X_pow_succ 0⟩

example : RingHom.ker (augmentation (σ := Fin 1) (R := ℚ) (k := 3)) ^ 3 ≠ ⊥ :=
  ker_augmentation_pow_ne_bot

example : (X 0 : TruncatedTotalDegree (Fin 1) ℚ 3) ^ 2 ∉
    RingHom.ker (augmentation (σ := Fin 1) (R := ℚ) (k := 3)) ^ 3 :=
  X_pow_notMem_ker_augmentation_pow_succ 0 (by norm_num)

/-- Over `ℤ`, `1 + X 0` is a unit, but `2 + X 0` is not although its augmentation is nonzero. -/
example : IsUnit (1 + X 0 : TruncatedTotalDegree (Fin 1) ℤ 3) := by
  rw [isUnit_iff]
  simp

example : ¬IsUnit (2 + X 0 : TruncatedTotalDegree (Fin 1) ℤ 3) := by
  rw [isUnit_iff]
  have h : augmentation (2 + X 0 : TruncatedTotalDegree (Fin 1) ℤ 3) = 2 := by
    rw [map_add, augmentation_X, add_zero, map_ofNat]
  rw [h, Int.isUnit_iff]
  norm_num

/-- Over `ℚ`, `2 + X 0` is a unit. -/
example : IsUnit (2 + X 0 : TruncatedTotalDegree (Fin 1) ℚ 3) := by
  rw [isUnit_iff, map_add, augmentation_X, add_zero, map_ofNat]
  exact isUnit_iff_ne_zero.mpr two_ne_zero

/-- Over a field the truncation is a local ring with maximal ideal the augmentation ideal, and an
element is a unit exactly when its augmentation is nonzero. -/
example : IsLocalRing (TruncatedTotalDegree (Fin 2) ℚ 3) := inferInstance

example : IsLocalRing.maximalIdeal (TruncatedTotalDegree (Fin 2) ℚ 3) =
    RingHom.ker augmentation := maximalIdeal_eq_ker_augmentation

example (x : TruncatedTotalDegree (Fin 2) ℚ 3) : IsUnit x ↔ augmentation x ≠ 0 :=
  (isUnit_iff x).trans isUnit_iff_ne_zero

/-- The algebra maps to a reduced algebra are unique: each is the augmentation. -/
example (f : TruncatedTotalDegree (Fin 2) ℚ 3 →ₐ[ℚ] ℚ) : f = augmentation :=
  Subsingleton.elim _ _

/-! ### The universal property -/

/-- The family sending both variables to `X ()` in `TruncatedTotalDegree Unit ℤ 2`. -/
theorem diagonal_span_pow :
    Ideal.span (Set.range fun _ : Fin 2 ↦ (X () : TruncatedTotalDegree Unit ℤ 2)) ^ (2 + 1) =
      ⊥ :=
  span_range_pow_eq_bot_of_forall_mem _ ker_augmentation_pow_succ _ fun _ ↦ by simp

/-- The lift sends the mixed product `X 0 * X 1` to `X () ^ 2 ≠ 0`. -/
example : lift (R := ℤ) (fun _ : Fin 2 ↦ (X () : TruncatedTotalDegree Unit ℤ 2))
    diagonal_span_pow (X 0 * X 1) = X () ^ 2 := by
  rw [map_mul, lift_X, lift_X, pow_two]

example : (X () : TruncatedTotalDegree Unit ℤ 2) ^ 2 ≠ 0 := X_pow_ne_zero () le_rfl

example (p : MvPolynomial (Fin 2) ℤ) :
    lift (R := ℤ) (fun _ : Fin 2 ↦ (X () : TruncatedTotalDegree Unit ℤ 2)) diagonal_span_pow
      (mk 2 p) = aeval (fun _ : Fin 2 ↦ (X () : TruncatedTotalDegree Unit ℤ 2)) p :=
  lift_mk p

/-- Both directions of `liftEquiv`. -/
example (f : TruncatedTotalDegree (Fin 2) ℤ 2 →ₐ[ℤ] TruncatedTotalDegree Unit ℤ 2) :
    liftEquiv ℤ _ 2 ((liftEquiv ℤ _ 2).symm f) = f :=
  (liftEquiv ℤ _ 2).apply_symm_apply f

example : ((liftEquiv ℤ (TruncatedTotalDegree Unit ℤ 2) 2).symm
    (lift (fun _ : Fin 2 ↦ X ()) diagonal_span_pow)).1 1 = X () := by
  rw [liftEquiv_symm_apply_coe, lift_X]

example : (liftEquiv ℤ (TruncatedTotalDegree Unit ℤ 2) 2).symm
    (lift (fun _ : Fin 2 ↦ X ()) diagonal_span_pow) = ⟨fun _ ↦ X (), diagonal_span_pow⟩ :=
  (liftEquiv ℤ _ 2).symm_apply_apply ⟨_, diagonal_span_pow⟩

/-- Lifting along an order-change map. -/
example : (lift (R := ℤ) (fun _ : Fin 2 ↦ (X () : TruncatedTotalDegree Unit ℤ 2))
    diagonal_span_pow).comp (truncate (by norm_num : 2 ≤ 5)) =
      lift (fun _ : Fin 2 ↦ (X () : TruncatedTotalDegree Unit ℤ 2))
        (span_range_pow_eq_bot_of_forall_mem _
          (ker_augmentation_pow_eq_bot (σ := Unit) (R := ℤ) (k := 2) (by norm_num)) _
            fun _ ↦ by simp) :=
  lift_comp_truncate _ _

/-! ### Canonical representatives and the basis -/

/-- The canonical representative of the class of `X 0 ^ 2 + X 0` in order `1` is `X 0`. -/
example : (ofRestrictTotalDegree.symm (mk 1 p₀) : MvPolynomial (Fin 2) ℤ) = MvPolynomial.X 0 := by
  rw [ofRestrictTotalDegree_symm_mk, Finset.sum_range_succ, Finset.sum_range_one, map_add,
    map_add, homogeneousComponent_of_mem (isHomogeneous_X_pow 0 2),
    homogeneousComponent_of_mem (isHomogeneous_X_pow 0 2),
    homogeneousComponent_of_mem (isHomogeneous_X ℤ 0),
    homogeneousComponent_of_mem (isHomogeneous_X ℤ 0)]
  norm_num

/-- In order `0` the canonical representative of the class of `X 0` is `0`. -/
example : (ofRestrictTotalDegree.symm (mk 0 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)) :
    MvPolynomial (Fin 2) ℤ) = 0 := by
  rw [ofRestrictTotalDegree_symm_mk, Finset.sum_range_one,
    homogeneousComponent_of_mem (isHomogeneous_X ℤ 0)]
  norm_num

example (q : restrictTotalDegree (Fin 2) ℤ 1) : ofRestrictTotalDegree q = mk 1 q.1 :=
  ofRestrictTotalDegree_apply q

example : basis (Fin 2) ℤ 1 ⟨Finsupp.single 0 1, by simp⟩ = X 0 := by
  rw [basis_apply]
  rfl

example : (basis (Fin 2) ℤ 1).repr (X 0) ⟨Finsupp.single 0 1, by simp⟩ = 1 := by
  rw [show (X 0 : TruncatedTotalDegree (Fin 2) ℤ 1) =
    basis (Fin 2) ℤ 1 ⟨Finsupp.single 0 1, by simp⟩ by rw [basis_apply]; rfl,
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-! ### Surjectivity from generators of the augmentation ideal -/

/-- A redundant pair of generators `X ()` and `X () ^ 2` of the augmentation ideal of
`TruncatedTotalDegree Unit ℚ 2`. -/
noncomputable abbrev gens : Fin 2 → TruncatedTotalDegree Unit ℚ 2 := ![X (), X () ^ 2]

theorem span_gens : Ideal.span (Set.range gens) =
    RingHom.ker (augmentation (σ := Unit) (R := ℚ) (k := 2)) := by
  rw [ker_augmentation]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Ideal.subset_span ⟨(), rfl⟩
    · exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (⟨(), rfl⟩ : (X () :
        TruncatedTotalDegree Unit ℚ 2) ∈ Set.range X)) 2 (by norm_num)
  · rintro _ ⟨⟨⟩, rfl⟩
    exact Ideal.subset_span ⟨0, rfl⟩

example : Function.Surjective
    (lift (R := ℚ) gens (by rw [span_gens, ker_augmentation_pow_succ]) :
      TruncatedTotalDegree (Fin 2) ℚ 2 →ₐ[ℚ] TruncatedTotalDegree Unit ℚ 2) :=
  lift_surjective_of_span_eq_ker augmentation ker_augmentation_pow_succ gens span_gens

/-! ### Displacements -/

/-- Over `ℤ`, the displacements of `c + X 0` in order `2` satisfy the condition of `lift`, and the
lift along them sends `X 0` to `X 0`. -/
example (c : ℤ) :
    lift (R := ℤ)
      (fun _ : Fin 1 ↦ (algebraMap ℤ _ c + X 0 : TruncatedTotalDegree (Fin 1) ℤ 2) -
        algebraMap ℤ _ (augmentation (algebraMap ℤ _ c + X 0 : TruncatedTotalDegree (Fin 1) ℤ 2)))
      (AlgHom.span_range_sub_algebraMap_pow_succ augmentation ker_augmentation_pow_succ
        fun _ : Fin 1 ↦ (algebraMap ℤ _ c + X 0 : TruncatedTotalDegree (Fin 1) ℤ 2)) (X 0) =
      X 0 := by
  rw [lift_X, map_add, AlgHom.commutes, augmentation_X, add_zero, Algebra.algebraMap_self,
    RingHom.id_apply, add_sub_cancel_left]

example {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] (ε : A →ₐ[R] R) {k : ℕ}
    (hε : RingHom.ker ε ^ (k + 1) = ⊥) (w : σ → A) :
    Ideal.span (Set.range fun i ↦ w i - algebraMap R A (ε (w i))) ^ (k + 1) = ⊥ :=
  AlgHom.span_range_sub_algebraMap_pow_succ ε hε w

/-! ### Coordinate projections -/

example : coordinateProjection (R := ℤ) (0 : Fin 2) (by norm_num : 2 ≤ 3) (X 0 + X 1) = X () := by
  rw [map_add, coordinateProjection_X, coordinateProjection_X]
  simp

/-- The projection keeps `X 0 ^ 2` but kills `X 0 ^ 3`, which is nonzero in order `3`. -/
example : coordinateProjection (R := ℤ) (0 : Fin 2) (by norm_num : 2 ≤ 3) (X 0 ^ 2) ≠ 0 ∧
    coordinateProjection (R := ℤ) (0 : Fin 2) (by norm_num : 2 ≤ 3) (X 0 ^ 3) = 0 ∧
    (X 0 : TruncatedTotalDegree (Fin 2) ℤ 3) ^ 3 ≠ 0 := by
  have h : coordinateProjection (R := ℤ) (0 : Fin 2) (by norm_num : 2 ≤ 3) (X 0) = X () := by
    simp
  refine ⟨?_, ?_, X_pow_ne_zero 0 le_rfl⟩
  · rw [map_pow, h]
    exact X_pow_ne_zero () le_rfl
  · rw [map_pow, h]
    exact X_pow_succ ()

example : augmentation.comp (coordinateProjection (R := ℤ) (0 : Fin 2) (by norm_num : 2 ≤ 3)) =
    augmentation :=
  augmentation_comp_coordinateProjection _ _

/-! ### Order one: the trivial square-zero extension -/

example : orderOneEquiv (X 0 : TruncatedTotalDegree (Fin 2) ℤ 1) =
    TrivSqZeroExt.inr (Pi.single 0 1) := orderOneEquiv_X 0

example : (orderOneEquiv (σ := Fin 2) (R := ℤ)).symm (TrivSqZeroExt.inr ![2, 3]) =
    2 • X 0 + 3 • X 1 := by
  rw [orderOneEquiv_symm_inr, Fin.sum_univ_two]
  rfl

example : (orderOneEquiv (algebraMap ℤ (TruncatedTotalDegree (Fin 2) ℤ 1) 5 + X 1)).fst = 5 := by
  rw [fst_orderOneEquiv, map_add, AlgHom.commutes, augmentation_X, add_zero]
  rfl

example : (orderOneEquiv (X 0 + X 1 : TruncatedTotalDegree (Fin 2) ℤ 1)).snd = ![1, 1] := by
  rw [map_add, orderOneEquiv_X, orderOneEquiv_X, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.snd_inr]
  ext i
  fin_cases i <;> rfl

example (v w : Fin 2 → ℤ) :
    Fintype.linearCombination ℤ (X : Fin 2 → TruncatedTotalDegree (Fin 2) ℤ 1) v *
      Fintype.linearCombination ℤ X w = 0 :=
  linearCombination_X_mul_linearCombination_X v w

/-! ### Additivity of the order of vanishing -/

/-- Over `ℤ`, an element whose square vanishes to order `3` vanishes to order `2`. -/
example (x : TruncatedTotalDegree (Fin 2) ℤ 2)
    (hx : x * x ∈ RingHom.ker (augmentation (σ := Fin 2) (R := ℤ) (k := 2)) ^ 3) :
    x ∈ RingHom.ker (augmentation (σ := Fin 2) (R := ℤ) (k := 2)) ^ 2 :=
  (mem_ker_augmentation_pow_or_of_mul_mem (a := 1) (b := 1) (by norm_num) hx).elim id id

/-- Over `ZMod 4` the hypothesis on zero divisors is needed: `(2 • X 0) ^ 2 = 0`, but
`2 • X 0` does not lie in the square of the augmentation ideal. -/
example : ((2 : ZMod 4) • X 0 : TruncatedTotalDegree (Fin 1) (ZMod 4) 2) *
      ((2 : ZMod 4) • X 0 : TruncatedTotalDegree (Fin 1) (ZMod 4) 2) = 0 ∧
    ((2 : ZMod 4) • X 0 : TruncatedTotalDegree (Fin 1) (ZMod 4) 2) ∉
      RingHom.ker (augmentation (σ := Fin 1) (R := ZMod 4) (k := 2)) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [smul_mul_smul_comm, show (2 * 2 : ZMod 4) = 0 by decide, zero_smul]
  · rw [X, ← map_smul, mk_mem_ker_augmentation_pow_iff (by norm_num),
      mem_pow_idealOfVars_iff']
    intro h
    have h1 := h (Finsupp.single 0 1) (by simp)
    simp only [coeff_smul, coeff_X, smul_eq_mul, ↓reduceIte, mul_one] at h1
    exact absurd h1 (by decide)

end MathlibExtTest.RingTheory.MvPolynomial.TruncatedTotalDegree
