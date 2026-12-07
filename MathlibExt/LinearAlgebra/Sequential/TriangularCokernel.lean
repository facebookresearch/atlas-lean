/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic.Abel

/-!
# Eliminating the scalar coordinates of an augmented triangular difference

For the transition `(a,v) ↦ (a, τ a + σ v)`, the previous-degree map
has a scalar head and a difference tail. Recovering the scalar coordinates
from the head and the scalar differences leaves the ordinary reverse
difference on the `V` coordinates. The resulting cokernel isomorphism is
proved from the original quotient maps and an explicit state decomposition.
It is natural for coefficient maps commuting with `σ` and `τ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace LinearMap.SequentialTriangular

universe u v w

variable {R : Type u} [Ring R]
  {V : Type v} [AddCommGroup V] [Module R V]

abbrev Coefficient := R × V
abbrev Previous := ℕ → Coefficient (R := R) (V := V)
abbrev State := R × Previous (R := R) (V := V)
abbrev Tail := ℕ → V

def transition (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    Coefficient (R := R) (V := V) →ₗ[R] Coefficient (R := R) (V := V) :=
  (LinearMap.fst R R V).prod
    (τ.comp (LinearMap.fst R R V) + σ.comp (LinearMap.snd R R V))

@[simp]
theorem transition_fst (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) (x : Coefficient (R := R) (V := V)) :
    (transition σ τ x).1 = x.1 := rfl

@[simp]
theorem transition_snd (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) (x : Coefficient (R := R) (V := V)) :
    (transition σ τ x).2 = τ x.1 + σ x.2 := rfl

def previous (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    Previous (R := R) (V := V) →ₗ[R] State (R := R) (V := V) where
  toFun x := ((x 0).1, fun n => transition σ τ (x (n + 1)) - x n)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext n
      simp only [map_add]
      abel
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · funext n
      simp only [map_smul, smul_sub]

/-- This raw coordinate formula is subsequently compared to the existing
native sequential product difference; it defines no derived-limit object. -/
def reverseDifference (σ : V →ₗ[R] V) : Tail (V := V) →ₗ[R] Tail (V := V) where
  toFun v := fun n => σ (v (n + 1)) - v n
  map_add' x y := by
    funext n
    simp only [map_add]
    abel
  map_smul' a x := by
    funext n
    simp only [map_smul, smul_sub]

/-- Finite recursion reconstructs all scalar coordinates from the
scalar head and the scalar part of each output difference. -/
def recoverScalar (s : State (R := R) (V := V)) : ℕ → R
  | 0 => s.1
  | n + 1 => recoverScalar s n + (s.2 n).1

@[simp]
theorem recoverScalar_zero (s : State (R := R) (V := V)) : recoverScalar s 0 = s.1 := rfl

@[simp]
theorem recoverScalar_succ (s : State (R := R) (V := V)) (n : ℕ) :
    recoverScalar s (n + 1) = recoverScalar s n + (s.2 n).1 := rfl

theorem recoverScalar_add (s t : State (R := R) (V := V)) (n : ℕ) :
    recoverScalar (s + t) n = recoverScalar s n + recoverScalar t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change recoverScalar (s + t) n + ((s + t).2 n).1 =
        (recoverScalar s n + (s.2 n).1) + (recoverScalar t n + (t.2 n).1)
      rw [ih]
      change (recoverScalar s n + recoverScalar t n) + ((s.2 n).1 + (t.2 n).1) = _
      abel

theorem recoverScalar_smul (a : R) (s : State (R := R) (V := V)) (n : ℕ) :
    recoverScalar (a • s) n = a • recoverScalar s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change recoverScalar (a • s) n + a • (s.2 n).1 =
        a • (recoverScalar s n + (s.2 n).1)
      rw [ih, smul_add]

def scalarLift : State (R := R) (V := V) →ₗ[R] Previous (R := R) (V := V) where
  toFun s := fun n => (recoverScalar s n, 0)
  map_add' s t := by
    funext n
    exact Prod.ext (recoverScalar_add s t n) (zero_add _).symm
  map_smul' a s := by
    funext n
    exact Prod.ext (recoverScalar_smul a s n) (smul_zero a).symm

def tailProjection : Previous (R := R) (V := V) →ₗ[R] Tail (V := V) where
  toFun x := fun n => (x n).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailLift : Tail (V := V) →ₗ[R] Previous (R := R) (V := V) where
  toFun v := fun n => (0, v n)
  map_add' x y := by funext n; exact Prod.ext (zero_add _).symm rfl
  map_smul' a x := by funext n; exact Prod.ext (smul_zero a).symm rfl

def tailInsertion : Tail (V := V) →ₗ[R] State (R := R) (V := V) where
  toFun v := (0, fun n => (0, v n))
  map_add' x y := by
    apply Prod.ext
    · exact (zero_add _).symm
    · funext n
      exact Prod.ext (zero_add _).symm rfl
  map_smul' a x := by
    apply Prod.ext
    · exact (smul_zero a).symm
    · funext n
      exact Prod.ext (smul_zero a).symm rfl

def extractTail (τ : R →ₗ[R] V) : State (R := R) (V := V) →ₗ[R] Tail (V := V) where
  toFun s := fun n => (s.2 n).2 - τ (recoverScalar s (n + 1))
  map_add' s t := by
    funext n
    change ((s.2 n).2 + (t.2 n).2) - τ (recoverScalar (s + t) (n + 1)) = _
    rw [recoverScalar_add, map_add]
    abel
  map_smul' a s := by
    funext n
    change a • (s.2 n).2 - τ (recoverScalar (a • s) (n + 1)) = _
    rw [recoverScalar_smul, map_smul, smul_sub]

@[simp]
theorem recoverScalar_previous (σ : V →ₗ[R] V) (τ : R →ₗ[R] V)
    (x : Previous (R := R) (V := V)) (n : ℕ) :
    recoverScalar (previous σ τ x) n = (x n).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change recoverScalar (previous σ τ x) n +
        ((transition σ τ (x (n + 1)) - x n).1) = (x (n + 1)).1
      rw [ih]
      change (x n).1 + ((x (n + 1)).1 - (x n).1) = (x (n + 1)).1
      abel

@[simp]
theorem recoverScalar_tailInsertion (v : Tail (V := V)) (n : ℕ) :
    recoverScalar (tailInsertion (R := R) v) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [recoverScalar_succ, tailInsertion, zero_add, add_zero] using ih

@[simp]
theorem extractTail_tailInsertion (τ : R →ₗ[R] V) (v : Tail (V := V)) :
    extractTail τ (tailInsertion (R := R) v) = v := by
  funext n
  simp only [extractTail, recoverScalar_tailInsertion, map_zero, sub_zero, tailInsertion]

theorem extractTail_previous (σ : V →ₗ[R] V) (τ : R →ₗ[R] V)
    (x : Previous (R := R) (V := V)) :
    extractTail τ (previous σ τ x) = reverseDifference σ (tailProjection x) := by
  funext n
  simp only [extractTail, recoverScalar_previous]
  change (τ (x (n + 1)).1 + σ (x (n + 1)).2 - (x n).2) - τ (x (n + 1)).1 =
    σ (x (n + 1)).2 - (x n).2
  abel

theorem previous_tailLift (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) (v : Tail (V := V)) :
    previous σ τ (tailLift (R := R) v) = tailInsertion (R := R) (reverseDifference σ v) := by
  apply Prod.ext
  · rfl
  · funext n
    apply Prod.ext
    · change (0 : R) - 0 = 0
      exact sub_self _
    · change τ 0 + σ (v (n + 1)) - v n = σ (v (n + 1)) - v n
      rw [map_zero, zero_add]

/-- An explicit decomposition of every output state proves that no
additional scalar obstruction survives in the original cokernel. -/
theorem state_decomposition (σ : V →ₗ[R] V) (τ : R →ₗ[R] V)
    (s : State (R := R) (V := V)) :
    previous σ τ (scalarLift s) + tailInsertion (R := R) (extractTail τ s) = s := by
  apply Prod.ext
  · change s.1 + 0 = s.1
    exact add_zero _
  · funext n
    apply Prod.ext
    · change (recoverScalar s (n + 1) - recoverScalar s n) + 0 = (s.2 n).1
      rw [recoverScalar_succ]
      abel
    · change (τ (recoverScalar s (n + 1)) + σ 0 - 0) +
        ((s.2 n).2 - τ (recoverScalar s (n + 1))) = (s.2 n).2
      rw [map_zero]
      abel

def previousMorphism (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :=
  ModuleCat.ofHom (previous σ τ)

def reverseDifferenceMorphism (σ : V →ₗ[R] V) := ModuleCat.ofHom (reverseDifference σ)

@[reassoc]
theorem extractTail_square (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    previousMorphism σ τ ≫ ModuleCat.ofHom (extractTail τ) =
      ModuleCat.ofHom tailProjection ≫ reverseDifferenceMorphism σ := by
  ext x
  exact extractTail_previous σ τ x

@[reassoc]
theorem tailInsertion_square (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    reverseDifferenceMorphism σ ≫ ModuleCat.ofHom (tailInsertion (R := R)) =
      ModuleCat.ofHom (tailLift (R := R)) ≫ previousMorphism σ τ := by
  ext v
  exact (previous_tailLift σ τ v).symm

def toTailCokernel (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    cokernel (previousMorphism σ τ) ⟶ cokernel (reverseDifferenceMorphism σ) :=
  cokernel.map _ _ (ModuleCat.ofHom tailProjection) (ModuleCat.ofHom (extractTail τ))
    (extractTail_square σ τ)

def fromTailCokernel (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    cokernel (reverseDifferenceMorphism σ) ⟶ cokernel (previousMorphism σ τ) :=
  cokernel.map _ _ (ModuleCat.ofHom (tailLift (R := R)))
    (ModuleCat.ofHom (tailInsertion (R := R))) (tailInsertion_square σ τ)

@[reassoc]
theorem toTailCokernel_projection (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    cokernel.π (previousMorphism σ τ) ≫ toTailCokernel σ τ =
      ModuleCat.ofHom (extractTail τ) ≫ cokernel.π (reverseDifferenceMorphism σ) := by
  simp only [toTailCokernel, cokernel.map, cokernel.π_desc]

@[reassoc]
theorem fromTailCokernel_projection (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    cokernel.π (reverseDifferenceMorphism σ) ≫ fromTailCokernel σ τ =
      ModuleCat.ofHom (tailInsertion (R := R)) ≫ cokernel.π (previousMorphism σ τ) := by
  simp only [fromTailCokernel, cokernel.map, cokernel.π_desc]

theorem toTailCokernel_fromTailCokernel (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    toTailCokernel σ τ ≫ fromTailCokernel σ τ = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (previousMorphism σ τ))).mp
  rw [← Category.assoc, toTailCokernel_projection, Category.assoc,
    fromTailCokernel_projection, Category.comp_id]
  ext s
  change (cokernel.π (previousMorphism σ τ)).hom
    (tailInsertion (R := R) (extractTail τ s)) =
      (cokernel.π (previousMorphism σ τ)).hom s
  have hs := congrArg (cokernel.π (previousMorphism σ τ)).hom (state_decomposition σ τ s)
  rw [map_add] at hs
  have hz : (cokernel.π (previousMorphism σ τ)).hom (previous σ τ (scalarLift s)) = 0 := by
    change ((previousMorphism σ τ) ≫ cokernel.π (previousMorphism σ τ)).hom (scalarLift s) = 0
    rw [cokernel.condition]
    rfl
  simpa only [hz, zero_add] using hs

theorem fromTailCokernel_toTailCokernel (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    fromTailCokernel σ τ ≫ toTailCokernel σ τ = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (reverseDifferenceMorphism σ))).mp
  rw [← Category.assoc, fromTailCokernel_projection, Category.assoc,
    toTailCokernel_projection, Category.comp_id]
  ext v
  exact congrArg (cokernel.π (reverseDifferenceMorphism σ)).hom
    (extractTail_tailInsertion τ v)

/-- The earned triangular elimination retains the original two quotient
projection laws. It supplies no derived interpretation by itself. -/
def cokernelIso (σ : V →ₗ[R] V) (τ : R →ₗ[R] V) :
    cokernel (previousMorphism σ τ) ≅ cokernel (reverseDifferenceMorphism σ) where
  hom := toTailCokernel σ τ
  inv := fromTailCokernel σ τ
  hom_inv_id := toTailCokernel_fromTailCokernel σ τ
  inv_hom_id := fromTailCokernel_toTailCokernel σ τ

section Naturality

variable {V' : Type w} [AddCommGroup V'] [Module R V']

def previousMap (e : V →ₗ[R] V') : Previous (R := R) (V := V) →ₗ[R] Previous (R := R) (V := V') where
  toFun x := fun n => ((x n).1, e (x n).2)
  map_add' x y := by funext n; exact Prod.ext rfl (e.map_add _ _)
  map_smul' a x := by funext n; exact Prod.ext rfl (e.map_smul _ _)

def stateMap (e : V →ₗ[R] V') : State (R := R) (V := V) →ₗ[R] State (R := R) (V := V') where
  toFun s := (s.1, previousMap e s.2)
  map_add' x y := by apply Prod.ext rfl; exact (previousMap e).map_add _ _
  map_smul' a x := by apply Prod.ext rfl; exact (previousMap e).map_smul _ _

def tailMap (e : V →ₗ[R] V') : Tail (V := V) →ₗ[R] Tail (V := V') where
  toFun x := fun n => e (x n)
  map_add' x y := by funext n; exact e.map_add _ _
  map_smul' a x := by funext n; exact e.map_smul _ _

@[simp]
theorem recoverScalar_stateMap (e : V →ₗ[R] V') (s : State (R := R) (V := V)) (n : ℕ) :
    recoverScalar (stateMap e s) n = recoverScalar s n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [recoverScalar_succ, stateMap, previousMap] using congrArg (· + (s.2 n).1) ih

theorem previous_naturality (e : V →ₗ[R] V')
    (σ : V →ₗ[R] V) (σ' : V' →ₗ[R] V') (τ : R →ₗ[R] V) (τ' : R →ₗ[R] V')
    (hσ : e.comp σ = σ'.comp e) (hτ : e.comp τ = τ')
    (x : Previous (R := R) (V := V)) :
    stateMap e (previous σ τ x) = previous σ' τ' (previousMap e x) := by
  apply Prod.ext
  · rfl
  · funext n
    apply Prod.ext
    · rfl
    · change e (τ (x (n + 1)).1 + σ (x (n + 1)).2 - (x n).2) =
        τ' (x (n + 1)).1 + σ' (e (x (n + 1)).2) - e (x n).2
      rw [map_sub, map_add, ← LinearMap.comp_apply, hτ,
        ← LinearMap.comp_apply, hσ]
      rfl

theorem reverseDifference_naturality (e : V →ₗ[R] V')
    (σ : V →ₗ[R] V) (σ' : V' →ₗ[R] V') (hσ : e.comp σ = σ'.comp e)
    (x : Tail (V := V)) :
    tailMap e (reverseDifference σ x) = reverseDifference σ' (tailMap e x) := by
  funext n
  change e (σ (x (n + 1)) - x n) = σ' (e (x (n + 1))) - e (x n)
  rw [map_sub, ← LinearMap.comp_apply, hσ]
  rfl

theorem extractTail_naturality (e : V →ₗ[R] V') (τ : R →ₗ[R] V) (τ' : R →ₗ[R] V')
    (hτ : e.comp τ = τ') (s : State (R := R) (V := V)) :
    tailMap e (extractTail τ s) = extractTail τ' (stateMap e s) := by
  funext n
  change e ((s.2 n).2 - τ (recoverScalar s (n + 1))) =
    e (s.2 n).2 - τ' (recoverScalar (stateMap e s) (n + 1))
  rw [map_sub, recoverScalar_stateMap, ← LinearMap.comp_apply, hτ]
  rfl

def previousCokernelMap (e : V →ₗ[R] V')
    (σ : V →ₗ[R] V) (σ' : V' →ₗ[R] V') (τ : R →ₗ[R] V) (τ' : R →ₗ[R] V')
    (hσ : e.comp σ = σ'.comp e) (hτ : e.comp τ = τ') :
    cokernel (previousMorphism σ τ) ⟶ cokernel (previousMorphism σ' τ') :=
  cokernel.map _ _ (ModuleCat.ofHom (previousMap e)) (ModuleCat.ofHom (stateMap e))
    (by ext x; exact previous_naturality e σ σ' τ τ' hσ hτ x)

def tailCokernelMap (e : V →ₗ[R] V')
    (σ : V →ₗ[R] V) (σ' : V' →ₗ[R] V') (hσ : e.comp σ = σ'.comp e) :
    cokernel (reverseDifferenceMorphism σ) ⟶ cokernel (reverseDifferenceMorphism σ') :=
  cokernel.map _ _ (ModuleCat.ofHom (tailMap e)) (ModuleCat.ofHom (tailMap e))
    (by ext x; exact reverseDifference_naturality e σ σ' hσ x)

@[reassoc]
theorem cokernelIso_naturality (e : V →ₗ[R] V')
    (σ : V →ₗ[R] V) (σ' : V' →ₗ[R] V') (τ : R →ₗ[R] V) (τ' : R →ₗ[R] V')
    (hσ : e.comp σ = σ'.comp e) (hτ : e.comp τ = τ') :
    previousCokernelMap e σ σ' τ τ' hσ hτ ≫ (cokernelIso σ' τ').hom =
      (cokernelIso σ τ).hom ≫ tailCokernelMap e σ σ' hσ := by
  apply (cancel_epi (cokernel.π (previousMorphism σ τ))).mp
  simp only [previousCokernelMap, tailCokernelMap, cokernelIso, cokernel.map,
    Category.assoc, cokernel.π_desc_assoc, toTailCokernel_projection_assoc]
  ext s
  exact congrArg (cokernel.π (reverseDifferenceMorphism σ')).hom
    (extractTail_naturality e τ τ' hτ s).symm

end Naturality

end LinearMap.SequentialTriangular
