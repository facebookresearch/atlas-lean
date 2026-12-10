/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Countable Roos differences and their actual first-coordinate boundary

For a linear endomorphism `ρ`, the countable difference is
`a n - ρ (a (n + 1))`. The tail difference retains the extra first
coordinate `ρ (a 0)`. Dropping that coordinate gives the original
difference, and its cokernel has a canonical boundary from the original
module. Finite weighted projections retain the actual quotient by
`range (ρ ^ (n + 1))`.
-/

@[expose] public noncomputable section

open scoped BigOperators

universe u v w

namespace LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]

abbrev Sequences (V : Type v) := ℕ → V

def shift (ρ : V →ₗ[k] V) : Sequences V →ₗ[k] Sequences V :=
  LinearMap.pi (fun n => ρ.comp (LinearMap.proj (n + 1)))

@[simp]
theorem shift_apply (ρ : V →ₗ[k] V) (a : Sequences V) (n : ℕ) :
    shift ρ a n = ρ (a (n + 1)) := rfl

def difference (ρ : V →ₗ[k] V) : Sequences V →ₗ[k] Sequences V :=
  LinearMap.id - shift ρ

@[simp]
theorem difference_apply (ρ : V →ₗ[k] V) (a : Sequences V) (n : ℕ) :
    difference ρ a n = a n - ρ (a (n + 1)) := rfl

def tailDifference (ρ : V →ₗ[k] V) : Sequences V →ₗ[k] Sequences V where
  toFun a
    | 0 => ρ (a 0)
    | n + 1 => a n - ρ (a (n + 1))
  map_add' a b := by
    funext n
    cases n <;> simp [map_add, sub_add_sub_comm]
  map_smul' c a := by
    funext n
    cases n <;> simp [map_smul, smul_sub]

@[simp]
theorem tailDifference_apply_zero (ρ : V →ₗ[k] V) (a : Sequences V) :
    tailDifference ρ a 0 = ρ (a 0) := rfl

@[simp]
theorem tailDifference_apply_succ (ρ : V →ₗ[k] V) (a : Sequences V) (n : ℕ) :
    tailDifference ρ a (n + 1) = difference ρ a n := rfl

def drop : Sequences V →ₗ[k] Sequences V :=
  LinearMap.pi (fun n => LinearMap.proj (n + 1))

@[simp]
theorem drop_apply (a : Sequences V) (n : ℕ) : drop a n = a (n + 1) := rfl

theorem drop_tailDifference (ρ : V →ₗ[k] V) :
    drop.comp (tailDifference ρ) = difference ρ := rfl

abbrev Cokernel (ρ : V →ₗ[k] V) := Sequences V ⧸ (difference ρ).range

abbrev TailCokernel (ρ : V →ₗ[k] V) := Sequences V ⧸ (tailDifference ρ).range

def boundary (ρ : V →ₗ[k] V) : V →ₗ[k] TailCokernel ρ :=
  (tailDifference ρ).range.mkQ.comp (LinearMap.single k (fun _ : ℕ => V) 0)

@[simp]
theorem boundary_apply (ρ : V →ₗ[k] V) (x : V) :
    boundary ρ x = (tailDifference ρ).range.mkQ (Pi.single 0 x) := rfl

def tailToCokernel (ρ : V →ₗ[k] V) : TailCokernel ρ →ₗ[k] Cokernel ρ :=
  (tailDifference ρ).range.liftQ ((difference ρ).range.mkQ.comp drop) (by
    rintro _ ⟨a, rfl⟩
    apply Submodule.Quotient.eq_zero_iff_mem.mpr
    exact ⟨a, rfl⟩)

@[simp]
theorem tailToCokernel_mkQ (ρ : V →ₗ[k] V) (a : Sequences V) :
    tailToCokernel ρ ((tailDifference ρ).range.mkQ a) =
      (difference ρ).range.mkQ (drop a) := rfl

@[simp]
theorem tailToCokernel_boundary (ρ : V →ₗ[k] V) (x : V) :
    tailToCokernel ρ (boundary ρ x) = 0 := by
  rw [boundary_apply, tailToCokernel_mkQ]
  have h : drop (Pi.single 0 x) = 0 := by
    funext n
    simp [drop_apply, Pi.single_apply]
  rw [h, map_zero]

/-- A boundary is zero exactly when the original root admits an actual
compatible infinite backward chain. -/
theorem boundary_eq_zero_iff (ρ : V →ₗ[k] V) (x : V) :
    boundary ρ x = 0 ↔
      ∃ a : Sequences V, a 0 = x ∧ ∀ n, ρ (a (n + 1)) = a n := by
  rw [boundary_apply, Submodule.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨fun n => Nat.casesOn n x b, rfl, ?_⟩
    intro n
    cases n with
    | zero =>
        simpa only [tailDifference_apply_zero, Pi.single_eq_same] using congrFun hb 0
    | succ n =>
        have h := congrFun hb (n + 1)
        have hz : b n - ρ (b (n + 1)) = 0 := by
          simpa only [tailDifference_apply_succ, difference_apply,
            Pi.single_apply, Nat.succ_ne_zero, if_false] using h
        exact (sub_eq_zero.mp hz).symm
  · rintro ⟨a, ha, h⟩
    refine ⟨fun n => a (n + 1), ?_⟩
    funext n
    cases n with
    | zero => simpa only [tailDifference_apply_zero, Pi.single_eq_same, ha] using h 0
    | succ n => simp [tailDifference_apply_succ, difference_apply, h, Pi.single_apply]

/-- The full adjacent sequence is exact for these actual cokernel maps. -/
theorem boundary_tailToCokernel_exact (ρ : V →ₗ[k] V) :
    Function.Exact (boundary ρ) (tailToCokernel ρ) := by
  intro q
  constructor
  · intro hq
    obtain ⟨b, rfl⟩ := (tailDifference ρ).range.mkQ_surjective q
    rw [tailToCokernel_mkQ, Submodule.Quotient.eq_zero_iff_mem] at hq
    obtain ⟨a, ha⟩ := hq
    refine ⟨b 0 - ρ (a 0), ?_⟩
    have hb : Pi.single 0 (b 0 - ρ (a 0)) = b - tailDifference ρ a := by
      funext n
      cases n with
      | zero => simp [tailDifference_apply_zero]
      | succ n =>
          have h := congrFun ha n
          simp only [difference_apply, drop_apply] at h
          simp [tailDifference_apply_succ, difference_apply, Pi.single_apply, h]
    rw [boundary_apply, hb, map_sub]
    have hz : (tailDifference ρ).range.mkQ (tailDifference ρ a) = 0 :=
      Submodule.Quotient.eq_zero_iff_mem.mpr ⟨a, rfl⟩
    rw [hz, sub_zero]
  · rintro ⟨x, rfl⟩
    exact tailToCokernel_boundary ρ x

def powerRange (ρ : V →ₗ[k] V) (n : ℕ) : Submodule k V := (ρ ^ n).range

theorem powerRange_antitone (ρ : V →ₗ[k] V) : Antitone (powerRange ρ) := by
  intro m n h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨x, rfl⟩
  exact ⟨(ρ ^ d) x, by simp only [pow_add, Module.End.mul_apply]⟩

def approximation (ρ : V →ₗ[k] V) (n : ℕ) : Sequences V →ₗ[k] V :=
  LinearMap.proj 0 - ∑ j ∈ Finset.range n,
    (ρ ^ (j + 1)).comp (LinearMap.proj (j + 1))

@[simp]
theorem approximation_zero (ρ : V →ₗ[k] V) (b : Sequences V) :
    approximation ρ 0 b = b 0 := by simp [approximation]

theorem approximation_succ (ρ : V →ₗ[k] V) (n : ℕ) (b : Sequences V) :
    approximation ρ (n + 1) b = approximation ρ n b - (ρ ^ (n + 1)) (b (n + 1)) := by
  simp only [approximation, Finset.sum_range_succ, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  abel

/-- The finite projection of the actual tail difference telescopes to
the original `(n + 1)`st power of the coefficient map. -/
theorem approximation_tailDifference (ρ : V →ₗ[k] V) (n : ℕ) (a : Sequences V) :
    approximation ρ n (tailDifference ρ a) = (ρ ^ (n + 1)) (a n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [approximation_succ, ih, tailDifference_apply_succ, difference_apply,
        map_sub, pow_succ, Module.End.mul_apply]
      abel

abbrev FiniteQuotient (ρ : V →ₗ[k] V) (n : ℕ) := V ⧸ powerRange ρ (n + 1)

def finiteProjection (ρ : V →ₗ[k] V) (n : ℕ) :
    TailCokernel ρ →ₗ[k] FiniteQuotient ρ n :=
  (tailDifference ρ).range.liftQ
    ((powerRange ρ (n + 1)).mkQ.comp (approximation ρ n)) (by
      rintro _ ⟨a, rfl⟩
      apply Submodule.Quotient.eq_zero_iff_mem.mpr
      change approximation ρ n (tailDifference ρ a) ∈ powerRange ρ (n + 1)
      rw [approximation_tailDifference]
      exact ⟨a n, rfl⟩)

@[simp]
theorem finiteProjection_mkQ (ρ : V →ₗ[k] V) (n : ℕ) (b : Sequences V) :
    finiteProjection ρ n ((tailDifference ρ).range.mkQ b) =
      (powerRange ρ (n + 1)).mkQ (approximation ρ n b) := rfl

@[simp]
theorem finiteProjection_boundary (ρ : V →ₗ[k] V) (n : ℕ) (x : V) :
    finiteProjection ρ n (boundary ρ x) = (powerRange ρ (n + 1)).mkQ x := by
  simp [boundary, finiteProjection_mkQ, approximation, Pi.single_apply]

def finiteTransition (ρ : V →ₗ[k] V) (m n : ℕ) (h : m ≤ n) :
    FiniteQuotient ρ n →ₗ[k] FiniteQuotient ρ m :=
  Submodule.factor (powerRange ρ (n + 1)) (powerRange ρ (m + 1))
    (powerRange_antitone ρ (Nat.succ_le_succ h))

@[simp]
theorem finiteTransition_mkQ (ρ : V →ₗ[k] V) (m n : ℕ) (h : m ≤ n) (x : V) :
    finiteTransition ρ m n h ((powerRange ρ (n + 1)).mkQ x) =
      (powerRange ρ (m + 1)).mkQ x := rfl

theorem finiteProjection_step (ρ : V →ₗ[k] V) (n : ℕ) :
    (finiteTransition ρ n (n + 1) (Nat.le_succ n)).comp (finiteProjection ρ (n + 1)) =
      finiteProjection ρ n := by
  ext q
  obtain ⟨b, rfl⟩ := (tailDifference ρ).range.mkQ_surjective q
  rw [LinearMap.comp_apply, finiteProjection_mkQ, finiteTransition_mkQ,
    finiteProjection_mkQ, approximation_succ, map_sub]
  have hz : (powerRange ρ (n + 1)).mkQ ((ρ ^ (n + 1)) (b (n + 1))) = 0 :=
    Submodule.Quotient.eq_zero_iff_mem.mpr ⟨b (n + 1), rfl⟩
  rw [hz, sub_zero]

/-- A genuine finite backward chain gives the retained root as a power
image; this lemma does not choose or assert an infinite lift. -/
theorem finiteBackwardChain_pow (ρ : V →ₗ[k] V) (n : ℕ)
    (a : Fin (n + 1) → V)
    (h : ∀ i : Fin n, ρ (a i.succ) = a i.castSucc) :
    (ρ ^ n) (a (Fin.last n)) = a 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
      let b : Fin (n + 1) → V := fun i => a i.succ
      have hb : ∀ i : Fin n, ρ (b i.succ) = b i.castSucc := by
        intro i
        have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
        simpa only [b, hi] using h i.succ
      calc
        (ρ ^ (n + 1)) (a (Fin.last (n + 1))) = ρ ((ρ ^ n) (b (Fin.last n))) := by
          rw [pow_succ', Module.End.mul_apply]
          rfl
        _ = ρ (b 0) := congrArg ρ (ih b hb)
        _ = a 0 := h 0

end LinearMap.CountableRoos
