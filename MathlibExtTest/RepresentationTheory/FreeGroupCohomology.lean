/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FreeGroupCohomology.Cayley
import MathlibExt.RepresentationTheory.FreeGroupCohomology.Higher
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

open FreeRegularCohomology CategoryTheory groupCohomology
noncomputable section
open scoped MonoidAlgebra
namespace RoseTests
variable {S : Type} (s : S) (A : Rep.{0} ℤ (FreeGroup S))

example (v : S → A) (t : S) : (values A).symm v (FreeGroup.of t) = v t :=
  (values_apply A _ t).symm.trans (congrFun ((values A).apply_symm_apply v) t)

example (z : cocycles₁ A) (t : S) : z (FreeGroup.of s * FreeGroup.of t)
    = A.ρ (FreeGroup.of s) (z (FreeGroup.of t)) + z (FreeGroup.of s) :=
  (mem_cocycles₁_iff _).mp z.2 ..

example (b : Base S) : D s (point (atHeight s b (-3))) =
    point (atHeight s b (-2)) - point (atHeight s b (-3)) := by rw [D_point, step_at]; rfl

example (b : Base S) : height (atHeight s b (-7)) = -7 := level_at ..
example (b : Base S) : foot s (atHeight s b 12) = b := foot_at ..
example (x : ℤ[FreeGroup S]) : primitive s (D s x) = x ∧ orbitSum s (D s x) = 0 :=
  ⟨primitive_D .., orbit_D ..⟩
example (s : Fin 2) : (Cayley.tree (Fin 2)).Adj 1 (FreeGroup.of s) := by
  rw [Cayley.underlying]; exact ⟨⟨s, 1⟩, Or.inl ⟨rfl, (one_mul _).symm⟩⟩

-- The coboundary of a vertex has opposite signs on its two adjacent edges in one direction.
example (s : Fin 2) : Cayley.gradient (Finsupp.single (1 : FreeGroup (Fin 2)) 3) ⟨s, 1⟩ = -3 := by
  rw [Cayley.gradient_read]; simp [Cayley.head, Cayley.tail, FreeGroup.of_ne_one]

example (s : Fin 2) :
    Cayley.gradient (Finsupp.single (1 : FreeGroup (Fin 2)) 3) ⟨s, (FreeGroup.of s)⁻¹⟩ = 3 := by
  rw [Cayley.gradient_read]; simp [Cayley.head, Cayley.tail, FreeGroup.of_ne_one]

example [Finite S] : (Cayley.tree S).IsTree := Cayley.isTree
example [Nonempty S] : Subsingleton (H0 (Rep.leftRegular ℤ (FreeGroup S))) := degreeZero
example : CategoryTheory.Limits.IsZero (groupCohomology A 2) := higher_zero A 0
example : CategoryTheory.Limits.IsZero (groupCohomology A 19) := higher_zero A 17
example : H1 (Rep.leftRegular ℤ (FreeGroup (Fin 1))) ≃+ ℤ := rankOne
example : rankOne (H1π (Rep.leftRegular ℤ (FreeGroup (Fin 1)))
    ((values _).symm (fun _ => point 1))) = 1 := by
  rw [rankOne_read]
  have e := values_apply (Rep.leftRegular ℤ (FreeGroup (Fin 1))) ((values _).symm
    (fun _ => point 1)) default
  rw [AddEquiv.apply_symm_apply] at e; rw [← e]; simp [point]
example : H1 (Rep.leftRegular ℤ (FreeGroup (Fin 3))) ≃+ (ℕ →₀ ℤ) := higherRank 0

-- A cochain on a single oriented edge of the rank-two tree survives the quotient by
-- finitely supported vertex gradients, with infinite order.
private def v (n : ℤ) (t : Fin 2) : ℤ[FreeGroup (Fin 2)] :=
  if t = 0 then MonoidAlgebra.single 1 n else 0
private def z (n : ℤ) := (values (Rep.leftRegular ℤ (FreeGroup (Fin 2)))).symm (v n)
private lemma z_read (n : ℤ) (t : Fin 2) : z n (FreeGroup.of t) = v n t :=
  (values_apply (Rep.leftRegular ℤ (FreeGroup (Fin 2))) _ t).symm.trans
    (congrFun ((values (Rep.leftRegular ℤ (FreeGroup (Fin 2)))).apply_symm_apply _) t)
private lemma single_class (n : ℤ) : Cayley.compactIso (H1π _ (z n)) =
    QuotientAddGroup.mk (Finsupp.single (⟨0, 1⟩ : Cayley.Edge (Fin 2)) n) := by
  apply Cayley.compact_read; rintro ⟨t, g⟩; rw [z_read]; by_cases ht : t = 0
  · subst t; by_cases hg : g = 1
    · subst g; simp [v]
    · simp [v, hg]
  · simp [v, ht]

example (n : ℤ) : (QuotientAddGroup.mk (Finsupp.single (⟨0, 1⟩ : Cayley.Edge (Fin 2)) n) :
    Cayley.compactH1 (Fin 2)) = 0 ↔ n = 0 := by
  rw [← single_class, AddEquiv.map_eq_zero_iff]
  constructor
  · intro h
    have hr := regular_read (0 : Fin 2) (z n)
    rw [h, map_zero, show values _ (z n) = v n from (values _).apply_symm_apply _] at hr
    have he : 0 = orbitSum (0 : Fin 2) (v n 0) := congrArg Prod.fst hr
    have hp : v n 0 = n • point 1 := by simp [v, point, MonoidAlgebra.smul_single]
    rw [hp, map_zsmul, orbitSum, extend_point, Finsupp.smul_single] at he
    exact (by simpa using he.symm)
  · rintro rfl; have hv : v 0 = 0 := by funext t; simp [v]
    change H1π _ ((values _).symm _) = _; rw [hv, map_zero, map_zero]

end RoseTests
