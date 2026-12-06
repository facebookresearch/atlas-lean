/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyLattice

/-! # Week 5 exercise 5.3: the join needs stability

Applicants `A = 0`, `B = 1`, `C = 2`, programs `x = 0`, `y = 1`, `z = 2`, with `A : x, y, z`,
`B : x, z, y`, `C : z, x, y` and `x : A, B, C`, `y : A, B, C`, `z : C, B, A`. The perfect
matchings `μ₁ = {Ax, By, Cz}` and `μ₂ = {Ay, Bx, Cz}` are not both stable (`μ₁` is, `μ₂` is
blocked by `A` and `x`), and giving each applicant the better of his two partners sends both `A`
and `B` to `x`: the men's best-partner function `menJoinFun` is not injective. The library's
`StableMatchingLattice.menJoinFun_injective` assumes both matchings stable for this reason.

Exercises 5.1 and 5.2 are covered by the library: 5.1 by `SC_sup_CS`, `SC_inf_CS` in
`CSLibExtTest.Algorithms.Lean.Matching.GaleShapleyLatticeTests` together with
`StableMatchingDistribLattice.not_lt_sup_symm_left`; 5.2 by
`StableMatchingDistribLattice.stableMeet`, `inf_symm_apply` and `not_lt_inf_apply_left`.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.Matching.LatticeExercises

open Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley (IsStable)
open MathlibExt.GameTheory.Matching.StableMatchingLattice (menJoinFun)

/-- A ranking of `Fin 3` from its list of choices `f` and the inverse list `g`. -/
def ranking (f g : Fin 3 → Fin 3) (h₁ : ∀ x, g (f x) = x) (h₂ : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 3) :=
  ⟨f, g, h₁, h₂⟩

def applicants : Fin 3 → Equiv.Perm (Fin 3) := ![
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide),
  ranking ![0, 2, 1] ![0, 2, 1] (by decide) (by decide),
  ranking ![2, 0, 1] ![1, 2, 0] (by decide) (by decide)]

def programs : Fin 3 → Equiv.Perm (Fin 3) := ![
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide),
  ranking ![0, 1, 2] ![0, 1, 2] (by decide) (by decide),
  ranking ![2, 1, 0] ![2, 1, 0] (by decide) (by decide)]

abbrev μ₁ : Equiv.Perm (Fin 3) := Equiv.refl (Fin 3)
abbrev μ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1

theorem isStable_iff_ranks (μ : Equiv.Perm (Fin 3)) :
    IsStable (mprefs applicants) (wprefs programs) μ ↔ ∀ m w : Fin 3,
      ¬ ((applicants m).symm w < (applicants m).symm (μ m) ∧
        (programs w).symm m < (programs w).symm (μ.symm w)) :=
  Iff.rfl

theorem isStable_μ₁ : IsStable (mprefs applicants) (wprefs programs) μ₁ :=
  (isStable_iff_ranks _).2 (by decide +kernel)

/-- `A` and `x` block `μ₂`. -/
theorem not_isStable_μ₂ : ¬ IsStable (mprefs applicants) (wprefs programs) μ₂ := by
  rw [isStable_iff_ranks]
  decide +kernel

/-- **Both `A` and `B` pick `x`.** -/
theorem menJoinFun_A_B :
    menJoinFun (mprefs applicants) μ₁ μ₂ 0 = 0 ∧ menJoinFun (mprefs applicants) μ₁ μ₂ 1 = 0 := by
  unfold menJoinFun
  decide +kernel

/-- **5.3: the applicant-wise join of two perfect matchings that are not both stable need not be
a matching.** -/
theorem not_injective_menJoinFun :
    ¬ Function.Injective (menJoinFun (mprefs applicants) μ₁ μ₂) := fun h =>
  absurd (h (menJoinFun_A_B.1.trans menJoinFun_A_B.2.symm)) (by decide)

#print axioms isStable_μ₁
#print axioms not_isStable_μ₂
#print axioms not_injective_menJoinFun

end CSLibExtTest.Algorithms.Lean.Matching.LatticeExercises
