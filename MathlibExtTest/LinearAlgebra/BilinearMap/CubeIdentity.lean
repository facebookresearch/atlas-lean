/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BilinearMap.CubeIdentity
public import MathlibExt.Algebra.Group.CrossEffect
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Abel

@[expose] public section

open Finset

/-! Tests for `MathlibExt.LinearAlgebra.BilinearMap.CubeIdentity`. -/

-- The subsets of `Fin 3`, listed.
theorem univ_finset_fin_three :
    (univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
  decide

-- The identity of the cube written out: for `q x = B x x`, the familiar identity
-- `q(x+y+z) - q(x+y) - q(x+z) - q(y+z) + q(x) + q(y) + q(z) = 0`.
example {M P : Type*} [AddCommGroup M] [AddCommGroup P] (B : M →+ M →+ P) (x y z : M) :
    B (x + y + z) (x + y + z) - B (x + y) (x + y) - B (x + z) (x + z) - B (y + z) (y + z) +
      B x x + B y y + B z z = 0 := by
  have h := B.cube_identity ![x, y, z] ![x, y, z]
  rw [univ_finset_fin_three] at h
  repeat rw [Finset.sum_insert (by decide)] at h
  rw [← h]
  simp [Finset.sum_insert]
  abel

-- The sum over the nonempty subsets vanishes as well.
example {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (B : M →+ N →+ P)
    (x : Fin 3 → M) (y : Fin 3 → N) :
    ∑ I : Finset (Fin 3) with I.Nonempty,
      ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ i ∈ I, y i) = 0 := by
  rw [Finset.sum_filter_of_ne fun I _ h => ?_]
  · exact B.cube_identity x y
  · by_contra hI
    rw [Finset.not_nonempty_iff_eq_empty.1 hI] at h
    simp at h

-- A bilinear map: multiplication on `ℚ`.
example (x y : Fin 3 → ℚ) :
    ∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • ((∑ i ∈ I, x i) * ∑ i ∈ I, y i) = 0 :=
  LinearMap.cube_identity (LinearMap.mul ℚ ℚ) x y

-- The inputs need only be commutative monoids: multiplication `ℕ →+ ℕ →+ ℤ`, followed by the
-- cast to `ℤ`.
example (x y : Fin 3 → ℕ) :
    ∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • (((∑ i ∈ I, x i) * ∑ i ∈ I, y i : ℕ) : ℤ) = 0 :=
  AddMonoidHom.cube_identity
    ((AddMonoidHom.compHom (Nat.castAddMonoidHom ℤ)).comp AddMonoidHom.mul) x y

/-! The identity in the notation of `MathlibExt.Algebra.Group.CrossEffect`. -/

-- `crossEffect 3` of `z ↦ B z.1 z.2` at `fun i => (x i, y i)` is minus the sum of the cube
-- identity.
private theorem crossEffect_three_eq_neg_sum {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (B : M →+ N →+ P) (x : Fin 3 → M) (y : Fin 3 → N) :
    crossEffect 3 (fun z : M × N => B z.1 z.2) (fun i => (x i, y i)) =
      -∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • B (∑ i ∈ I, x i) (∑ i ∈ I, y i) := by
  rw [crossEffect_eq_sum_sub, ← sum_neg_distrib]
  simp [Prod.fst_sum, Prod.snd_sum, pow_add]

-- The identity of the cube, as
-- `crossEffect 3 (fun z : M × N => B z.1 z.2) (fun i => (x i, y i)) = 0`.
example {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (B : M →+ N →+ P)
    (x : Fin 3 → M) (y : Fin 3 → N) :
    crossEffect 3 (fun z : M × N => B z.1 z.2) (fun i => (x i, y i)) = 0 := by
  rw [crossEffect_three_eq_neg_sum, B.cube_identity, neg_zero]

-- Its diagonal case is `AddMonoidHom.isPointedOfDegree_two_apply_self`, and conversely.
private theorem crossEffect_three_apply_self {M P : Type*} [AddCommGroup M] [AddCommGroup P]
    (β : M →+ M →+ P) (x : Fin 3 → M) :
    crossEffect 3 (fun z => β z z) x =
      -∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • β (∑ i ∈ I, x i) (∑ i ∈ I, x i) := by
  rw [← crossEffect_three_eq_neg_sum]
  exact crossEffect_comp_addMonoidHom 3 (fun z : M × M => β z.1 z.2)
    ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) x

example {M P : Type*} [AddCommGroup M] [AddCommGroup P] (β : M →+ M →+ P) (x : Fin 3 → M) :
    ∑ I : Finset (Fin 3), ((-1 : ℤ) ^ #I) • β (∑ i ∈ I, x i) (∑ i ∈ I, x i) = 0 := by
  have h := congrFun β.isPointedOfDegree_two_apply_self x
  rw [Pi.zero_apply, crossEffect_three_apply_self, neg_eq_zero] at h
  exact h

example {M P : Type*} [AddCommGroup M] [AddCommGroup P] (β : M →+ M →+ P) :
    IsPointedOfDegree 2 (fun z => β z z) :=
  funext fun x => by rw [Pi.zero_apply, crossEffect_three_apply_self, β.cube_identity, neg_zero]

end
