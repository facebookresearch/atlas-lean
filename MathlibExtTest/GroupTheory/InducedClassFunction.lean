/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InducedClassFunction
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for induction by right-coset representatives

For the point stabilizer in `S₄`, a proper nonnormal subgroup isomorphic to `S₃`, these
tests induce the class function with value `2` at the identity and `-1` elsewhere over `ℚ`.
Representatives are obtained from the orbit-stabilizer equivalence. The induced values are
`8` at the identity, `-2` at a transposition (two contributing and two excluded cosets),
and `0` at a four-cycle (all cosets excluded).

Sources: P. Etingof et al., Introduction to representation theory, January 10, 2011,
https://math.mit.edu/~etingof/replect.pdf, Theorem 4.32 and the Remark after it, p. 55, for
characters; V. Serganova, Representation theory lecture notes, week 4 (September 27, 2005),
https://math.berkeley.edu/~serganov/math252/notes4.pdf, Lemma 2.2 and the definition of
$\mathrm{Ind}_H^G$ on class functions after Theorem 2.4, for class functions, with
representatives `r` of the left cosets `r H` (so `r⁻¹` represents the right coset `H r⁻¹`).
-/

namespace MathlibExtTest.GroupTheory.InducedClassFunction
open Equiv
open MathlibExt.GroupTheory.ClassFunctionWanted
open MathlibExt.GroupTheory.InducedClassFunctionWanted

private abbrev G := Perm (Fin 4)
private abbrev H : Subgroup G := MulAction.stabilizer G (0 : Fin 4)

noncomputable local instance : DecidablePred (· ∈ H) := fun _ => Classical.propDecidable _

private noncomputable def cosetPoint : Quotient (QuotientGroup.rightRel H) ≃ Fin 4 :=
  (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).trans
    ((MulAction.orbitEquivQuotientStabilizer G (0 : Fin 4)).symm.trans
      ((Set.equivOfEq (MulAction.orbit_eq_univ G (0 : Fin 4))).trans (Equiv.Set.univ _)))

private theorem cosetPoint_mk (x : G) : cosetPoint (Quotient.mk _ x) = x⁻¹ 0 := rfl

private noncomputable def reps (σ : Quotient (QuotientGroup.rightRel H)) : G :=
  swap 0 (cosetPoint σ)

private theorem reps_section (σ : Quotient (QuotientGroup.rightRel H)) :
    Quotient.mk _ (reps σ) = σ := by
  apply cosetPoint.injective
  rw [cosetPoint_mk]
  simp [reps]

open scoped Classical in
private noncomputable def ψ (x : H) : ℚ := if x = 1 then 2 else -1

private theorem ψ_class : IsClassFunction ψ := by
  intro x a
  have h : a * x * a⁻¹ = 1 ↔ x = 1 := by
    rw [mul_inv_eq_one, mul_eq_left]
  simp only [ψ, h]

open scoped Classical in
private theorem induced_sum (g : G) :
    ClassFunction.induced H (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) g =
      ∑ i : Fin 4,
        if hi : swap 0 i * g * (swap 0 i)⁻¹ ∈ H then
          ψ ⟨swap 0 i * g * (swap 0 i)⁻¹, hi⟩ else 0 := by
  exact (induced_eq_sum_rightCosetRep G H ℚ ψ ψ_class reps reps_section g).trans
    (Fintype.sum_equiv cosetPoint _ _ fun _ => rfl)

open scoped Classical in
private theorem induced_one : ClassFunction.induced H
    (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) 1 = 8 := by
  rw [induced_sum]
  norm_num [Fin.sum_univ_succ, ψ]

open scoped Classical in
private theorem induced_transposition : ClassFunction.induced H
    (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) (swap 1 2) = -2 := by
  rw [induced_sum]
  simp only [Fin.sum_univ_succ, ψ, Subtype.ext_iff, OneMemClass.coe_one,
    mul_inv_eq_one, mul_eq_left]
  norm_num [H, MulAction.mem_stabilizer_iff, Perm.smul_def,
    Perm.coe_mul, swap_apply_def]

open scoped Classical in
private theorem induced_fourCycle : ClassFunction.induced H
    (fun x => if hx : x ∈ H then ψ ⟨x, hx⟩ else 0) (finRotate 4) = 0 := by
  rw [induced_sum]
  simp only [Fin.sum_univ_succ, ψ, Subtype.ext_iff, OneMemClass.coe_one,
    mul_inv_eq_one, mul_eq_left]
  norm_num [H, MulAction.mem_stabilizer_iff, Perm.smul_def,
    Perm.coe_mul, swap_apply_def]

end MathlibExtTest.GroupTheory.InducedClassFunction
