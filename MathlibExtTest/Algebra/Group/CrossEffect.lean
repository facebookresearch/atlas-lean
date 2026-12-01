/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Group.CrossEffect
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Tests for `MathlibExt.Algebra.Group.CrossEffect`. -/

-- `𝒟₃` written out.
example {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) (x y z : A) :
    crossEffect 3 f ![x, y, z] =
      f (x + y + z) - f (x + y) - f (x + z) - f (y + z) + f x + f y + f z := by
  rw [show (![x, y, z] : Fin 3 → A) = Fin.cons x (Fin.cons y ![z]) from rfl,
    crossEffect_cons_cons 1 f x y ![z]]
  simp [crossEffect_two, add_assoc]
  abel

-- `𝒟₂` in the multiplicative notation.
example {A G : Type*} [AddCommGroup A] [CommGroup G] (f : A → G) (x y : A) :
    mulCrossEffect 2 f ![x, y] = f (x + y) / f x / f y := by
  simp [mulCrossEffect_eq_toMul, crossEffect_two]

-- `𝒟₂` along the diagonal against Mathlib's iterated forward differences.
example (f : ℤ → ℤ) : crossEffect 2 f ![1, 1] = (fwdDiff 1)^[2] f 0 - f 0 := by
  simp [crossEffect_eq_foldl_fwdDiff]

-- `x ↦ x * x` on `ℤ` is pointed of degree `2`, but not of degree `1`.
example : IsPointedOfDegree 2 (fun x : ℤ => x * x) :=
  (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ).isPointedOfDegree_two_apply_self

example : ¬ IsPointedOfDegree 1 (fun x : ℤ => x * x) := by
  rw [isPointedOfDegree_one_iff]
  intro h
  have := h 1 1
  norm_num at this

-- A pointed map of degree `2` that is not a quadratic map: `x ↦ x * x - x` on `ℤ`.
example : IsPointedOfDegree 2 (fun x : ℤ => x * x - x) ∧
    ¬ ∃ Q : QuadraticMap ℤ ℤ ℤ, ⇑Q = fun x => x * x - x := by
  refine ⟨isPointedOfDegree_succ_iff.2 fun a => isPointedOfDegree_one_iff.2 fun s t => by ring,
    ?_⟩
  rintro ⟨Q, hQ⟩
  have h := Q.map_smul (2 : ℤ) 1
  rw [hQ] at h
  norm_num at h

-- A nonzero constant map is pointed of no degree.
example (n : ℕ) : ¬ IsPointedOfDegree n (fun _ : ℤ => (1 : ℤ)) := fun h => by
  simpa using h.map_zero

-- `Hom⁽⁰⁾` is trivial, and the groups `Hom⁽ⁿ⁾` increase with `n`.
example : pointedMapsOfDegree 0 ℤ ℤ = ⊥ := pointedMapsOfDegree_zero

example : pointedMapsOfDegree 1 ℤ ℤ ≤ pointedMapsOfDegree 3 ℤ ℤ :=
  pointedMapsOfDegree_mono (by norm_num)

-- An additive homomorphism is pointed of degree `1`, hence of every degree `n ≥ 1`.
example (n : ℕ) (hn : 1 ≤ n) : (fun x : ℤ => 3 * x) ∈ pointedMapsOfDegree n ℤ ℤ :=
  (AddMonoidHom.isPointedOfDegree_one (AddMonoidHom.mulLeft (3 : ℤ))).mono hn

-- `x ↦ g ^ x` is a pointed map of degree `1` from `ℤ` to a commutative group.
example {G : Type*} [CommGroup G] (g : G) : (fun x : ℤ => g ^ x) ∈ mulPointedMapsOfDegree 2 ℤ G :=
  (isMulPointedOfDegree_one_iff.2 fun a b => zpow_add g a b).mono (by norm_num)

-- A pointed map of degree `n` to a multiplicative group takes the value `1` at `0`.
example {G : Type*} [CommGroup G] (n : ℕ) (f : ℤ → G) (hf : IsMulPointedOfDegree n f) :
    f 0 = 1 :=
  hf.map_zero

end
