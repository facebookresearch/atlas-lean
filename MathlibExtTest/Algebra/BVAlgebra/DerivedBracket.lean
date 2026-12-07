/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.BVAlgebra.DerivedBracket
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public noncomputable section

open MathlibExt Polynomial TrivSqZeroExt

namespace MathlibExtTest.DerivedBracket

/-! ### A nontrivial model: `R[x] ⊗ Λ[ξ]` with `Δ = ∂ₓ ∂_ξ`

The algebra `R[x][ξ]/(ξ²)`, realised as `TrivSqZeroExt R[X] R[X]` (the element `(p, q)` is
`p + q ξ`), graded with `R[x]` in degree `0` and `R[x] ξ` in degree `1`, with `d = 0` and
`Δ (p + q ξ) = q'`. Its bracket satisfies `[x, ξ] = -1`, which is nonzero when `R` is
nontrivial. -/

variable (R : Type*) [CommRing R]

/-- The algebra `R[x][ξ]/(ξ²)`. -/
abbrev Dual := TrivSqZeroExt R[X] R[X]

/-- Degree `0`: the elements `p`. -/
def grade0 : Submodule R (Dual R) where
  carrier := {a | a.snd = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' r a ha := by simp_all

/-- Degree `1`: the elements `q ξ`. -/
def grade1 : Submodule R (Dual R) where
  carrier := {a | a.fst = 0}
  add_mem' ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' r a ha := by simp_all

/-- The grading: `R[x]` in degree `0`, `R[x] ξ` in degree `1`. -/
def grading (n : ℤ) : Submodule R (Dual R) :=
  if n = 0 then grade0 R else if n = 1 then grade1 R else ⊥

variable {R}

theorem mem_grading_zero {a : Dual R} : a ∈ grading R 0 ↔ a.snd = 0 := by
  simp [grading, grade0]

theorem mem_grading_one {a : Dual R} : a ∈ grading R 1 ↔ a.fst = 0 := by
  simp [grading, grade1]

theorem mem_grading_of_ne {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) {a : Dual R} :
    a ∈ grading R n ↔ a = 0 := by
  simp [grading, h0, h1]

theorem eq_inl_of_mem_zero {a : Dual R} (h : a ∈ grading R 0) : a = inl a.fst := by
  ext <;> simp [mem_grading_zero.1 h]

theorem eq_inr_of_mem_one {a : Dual R} (h : a ∈ grading R 1) : a = inr a.snd := by
  ext <;> simp [mem_grading_one.1 h]

/-- Every element of a grading piece is `inl p`, `inr q` or `0`. -/
theorem mem_grading_cases {n : ℤ} {a : Dual R} (h : a ∈ grading R n) :
    (n = 0 ∧ a = inl a.fst) ∨ (n = 1 ∧ a = inr a.snd) ∨ a = 0 := by
  by_cases h0 : n = 0
  · subst h0; exact Or.inl ⟨rfl, eq_inl_of_mem_zero h⟩
  by_cases h1 : n = 1
  · subst h1; exact Or.inr (Or.inl ⟨rfl, eq_inr_of_mem_one h⟩)
  · exact Or.inr (Or.inr ((mem_grading_of_ne h0 h1).1 h))

instance : SetLike.GradedMonoid (grading R) where
  one_mem := mem_grading_zero.2 (by simp)
  mul_mem := by
    intro i j a b ha hb
    rcases mem_grading_cases ha with ⟨rfl, ha'⟩ | ⟨rfl, ha'⟩ | rfl
    · rcases mem_grading_cases hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
      · rw [ha', hb', zero_add, mem_grading_zero]; simp
      · rw [ha', hb', zero_add, mem_grading_one]; simp
      · simp
    · rcases mem_grading_cases hb with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | rfl
      · rw [ha', hb', add_zero, mem_grading_one]; simp
      · rw [ha', hb', inr_mul_inr]; exact zero_mem _
      · simp
    · simp

/-- The decomposition `p + q ξ ↦ (p, q ξ)`. -/
def decomposeFun (a : Dual R) : DirectSum ℤ fun n => grading R n :=
  DirectSum.of (fun n => grading R n) 0 ⟨inl a.fst, mem_grading_zero.2 (by simp)⟩ +
    DirectSum.of (fun n => grading R n) 1 ⟨inr a.snd, mem_grading_one.2 (by simp)⟩

theorem decomposeFun_add (a b : Dual R) :
    decomposeFun (a + b) = decomposeFun a + decomposeFun b := by
  have h0 : (⟨inl (a + b).fst, mem_grading_zero.2 (by simp)⟩ : grading R 0) =
      ⟨inl a.fst, mem_grading_zero.2 (by simp)⟩ + ⟨inl b.fst, mem_grading_zero.2 (by simp)⟩ :=
    Subtype.ext (by simp)
  have h1 : (⟨inr (a + b).snd, mem_grading_one.2 (by simp)⟩ : grading R 1) =
      ⟨inr a.snd, mem_grading_one.2 (by simp)⟩ + ⟨inr b.snd, mem_grading_one.2 (by simp)⟩ :=
    Subtype.ext (by simp)
  rw [decomposeFun, h0, h1, map_add, map_add, decomposeFun, decomposeFun]
  abel

theorem decomposeFun_zero : decomposeFun (0 : Dual R) = 0 := by
  have h0 : (⟨inl (0 : Dual R).fst, mem_grading_zero.2 (by simp)⟩ : grading R 0) = 0 :=
    Subtype.ext (by simp)
  have h1 : (⟨inr (0 : Dual R).snd, mem_grading_one.2 (by simp)⟩ : grading R 1) = 0 :=
    Subtype.ext (by simp)
  rw [decomposeFun, h0, h1, map_zero, map_zero, add_zero]

instance : DirectSum.Decomposition (grading R) where
  decompose' := decomposeFun
  left_inv a := by
    simp [decomposeFun, DirectSum.coeAddMonoidHom_of, inl_fst_add_inr_snd_eq]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simpa using decomposeFun_zero
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases mem_grading_cases y.2 with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | hy
      · have e1 : (⟨inr (y : Dual R).snd, mem_grading_one.2 (by simp)⟩ : grading R 1) = 0 :=
          Subtype.ext (by rw [hy]; simp)
        have e0 : (⟨inl (y : Dual R).fst, mem_grading_zero.2 (by simp)⟩ : grading R 0) = y :=
          Subtype.ext hy.symm
        rw [decomposeFun, e0, e1, map_zero, add_zero]
      · have e0 : (⟨inl (y : Dual R).fst, mem_grading_zero.2 (by simp)⟩ : grading R 0) = 0 :=
          Subtype.ext (by rw [hy]; simp)
        have e1 : (⟨inr (y : Dual R).snd, mem_grading_one.2 (by simp)⟩ : grading R 1) = y :=
          Subtype.ext hy.symm
        rw [decomposeFun, e0, e1, map_zero, zero_add]
      · have : y = 0 := Subtype.ext hy
        rw [this, ZeroMemClass.coe_zero, map_zero, decomposeFun_zero]
    | add x y hx hy => rw [map_add, decomposeFun_add, hx, hy]

instance : GradedAlgebra (grading R) where

/-- `Δ (p + q ξ) = q'`. -/
def delta : Dual R →ₗ[R] Dual R where
  toFun a := inl (derivative a.snd)
  map_add' a b := by simp
  map_smul' r a := by ext <;> simp

@[simp]
theorem delta_apply (a : Dual R) : delta a = inl (derivative a.snd) := rfl

/-- The dGBV algebra `R[x] ⊗ Λ[ξ]` with `d = 0` and `Δ = ∂ₓ ∂_ξ`. -/
def model : DGBVAlgebra (grading R) where
  d := 0
  delta := delta
  d_mem _ := zero_mem _
  delta_mem {n x} hx := by
    rcases mem_grading_cases hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl
    · rw [hx']; simp
    · rw [hx', sub_self, mem_grading_zero]; simp
    · simp
  d_d _ := rfl
  delta_delta x := by simp
  d_delta x := by simp
  mul_comm_of_mem {m n x y} hx hy := by
    rcases mem_grading_cases hx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | rfl
    · simp [_root_.mul_comm x y]
    · rcases mem_grading_cases hy with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | rfl
      · simp [_root_.mul_comm x y]
      · rw [hx', hy', inr_mul_inr, inr_mul_inr, smul_zero]
      · simp
    · simp
  d_mul := by simp
  bv {m n α β} hα hβ γ := by
    rcases mem_grading_cases hα with ⟨rfl, hα'⟩ | ⟨rfl, hα'⟩ | rfl
    · rcases mem_grading_cases hβ with ⟨rfl, hβ'⟩ | ⟨rfl, hβ'⟩ | rfl
      all_goals try rw [hα', hβ']
      all_goals refine TrivSqZeroExt.ext ?_ ?_ <;>
        simp [bvBracketOfDegree_apply, Units.smul_def, derivative_mul] <;> ring
    · rcases mem_grading_cases hβ with ⟨rfl, hβ'⟩ | ⟨rfl, hβ'⟩ | rfl
      all_goals try rw [hα', hβ']
      all_goals refine TrivSqZeroExt.ext ?_ ?_ <;>
        simp [bvBracketOfDegree_apply, Units.smul_def, derivative_mul,
          Int.negOnePow_even 2 even_two] <;> ring
    · simp

/-- In the model, `[x, ξ] = -1`, over any commutative ring. -/
example : (model (R := R)).bracket (inl X) (inr 1) = -1 := by
  rw [(model (R := R)).bracket_eq (mem_grading_zero.2 (by simp))]
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [model]

/-- Over a nontrivial commutative ring, the bracket of the model is nonzero: `[x, ξ] ≠ 0`. -/
example [Nontrivial R] : (model (R := R)).bracket (inl X) (inr 1) ≠ 0 := by
  have h : (model (R := R)).bracket (inl X) (inr 1) = -1 := by
    rw [(model (R := R)).bracket_eq (mem_grading_zero.2 (by simp))]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [model]
  rw [h]
  exact neg_ne_zero.2 one_ne_zero

/-- Over `ℤ`, the bracket of the model is nonzero. -/
example : (model (R := ℤ)).bracket (inl X) (inr 1) ≠ 0 := by
  have h : (model (R := ℤ)).bracket (inl X) (inr 1) = -1 := by
    rw [(model (R := ℤ)).bracket_eq (mem_grading_zero.2 (by simp))]
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [model]
  rw [h]
  exact neg_ne_zero.2 one_ne_zero

/-! ### Consequences in any dGBV algebra -/

section General

variable {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  (G : DGBVAlgebra 𝒜)

/-! Graded Jacobi identity and antisymmetry in low degrees. -/

example {α β γ : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 2) :
    G.bracket α (G.bracket β γ) = G.bracket (G.bracket α β) γ + G.bracket β (G.bracket α γ) := by
  rw [G.bracket_bracket hα hβ, show ((1 + 1) * (2 + 1) : ℤ) = 2 * 3 from rfl, Int.negOnePow_two_mul,
    one_smul]

example {α β : A} (hα : α ∈ 𝒜 1) (hβ : β ∈ 𝒜 1) : G.bracket α β = -G.bracket β α := by
  rw [G.bracket_antisymm hα hβ, show ((1 + 1) * (1 + 1) : ℤ) = 2 * 2 from rfl,
    Int.negOnePow_two_mul, one_smul]

/-! The square of the deformed differential for an element of degree `2`, as in deformation
theory. -/

example [Invertible (2 : R)] {φ : A} (hφ : φ ∈ 𝒜 2) :
    (∀ x, (G.d + G.bracket φ) ((G.d + G.bracket φ) x) = 0) ↔
      ∀ x, G.bracket (G.d φ + ⅟(2 : R) • G.bracket φ φ) x = 0 :=
  G.deformed_sq_eq_zero_iff hφ even_two

example {φ : A} (hφ : φ ∈ 𝒜 2) (x : A) :
    (2 : R) • (G.d + G.bracket φ) ((G.d + G.bracket φ) x) =
      G.bracket ((2 : R) • G.d φ + G.bracket φ φ) x :=
  G.two_smul_deformed_sq hφ even_two x

end General

end MathlibExtTest.DerivedBracket
