/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.KoszulComplex.Finsupp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Module.ULift
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite-support Koszul signs and a nonzero integral resolution

The two-coordinate differential for coefficients (2,3) is 2e1 minus 3e0.
For the one-coordinate coefficient two, every injectively indexed finite
subfamily is weakly regular. The production factory therefore gives a
projective resolution of the integral quotient by two, whose unit survives.
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace FinsuppResolutionTests
private abbrev pair : Fin 2 → ℤ := ![2, 3]
private abbrev b (i : Fin 2) : Fin 2 →₀ ℤ := Finsupp.single i 1
example :
    ((KoszulComplex.finsuppComplex ℤ pair).d 2 1).hom
      (exteriorPower.ιMulti ℤ 2 (fun i => b i)) =
      (2 : ℤ) • exteriorPower.ιMulti ℤ 1 (fun _ => b 1) -
        (3 : ℤ) • exteriorPower.ιMulti ℤ 1 (fun _ => b 0) := by
  change ((KoszulComplex.complex ℤ (Fin 2 →₀ ℤ)
    (KoszulComplex.finsuppFunctional ℤ pair)).d (1 + 1) 1).hom _ = _
  rw [KoszulComplex.complex_d_succ]
  change KoszulComplex.differential ℤ (Fin 2 →₀ ℤ)
    (KoszulComplex.finsuppFunctional ℤ pair) 1
      (exteriorPower.ιMulti ℤ 2 (fun i => Finsupp.single i 1)) = _
  have h0 : (fun q : Fin 1 => Finsupp.single ((0 : Fin 2).succAbove q) (1 : ℤ)) =
      fun _ : Fin 1 => b 1 := by funext i; fin_cases i; rfl
  have h1 : (fun q : Fin 1 => Finsupp.single ((1 : Fin 2).succAbove q) (1 : ℤ)) =
      fun _ : Fin 1 => b 0 := by funext i; fin_cases i; rfl
  rw [KoszulComplex.finsuppDifferential_apply_basis, Fin.sum_univ_two, h0, h1]
  change (2 : ℤ) • exteriorPower.ιMulti ℤ 1 (fun _ => b 1) +
    (-3 : ℤ) • exteriorPower.ιMulti ℤ 1 (fun _ => b 0) = _
  simp only [neg_smul, sub_eq_add_neg]
private abbrev a (_ : Fin 1) : ℤ := 2
private lemma regular_two : RingTheory.Sequence.IsWeaklyRegular ℤ [(2 : ℤ)] := by
  rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  change Function.Injective (fun x : ℤ => (2 : ℤ) * x)
  intro x y h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
private lemma regular_all :
    ∀ {n : ℕ}, ∀ f : Fin n → Fin 1, Function.Injective f →
      RingTheory.Sequence.IsWeaklyRegular ℤ (List.ofFn fun j => a (f j)) := by
  intro n f hf
  have hn : n ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · change RingTheory.Sequence.IsWeaklyRegular ℤ []
    exact RingTheory.Sequence.IsWeaklyRegular.nil ℤ ℤ
  · change RingTheory.Sequence.IsWeaklyRegular ℤ [(2 : ℤ)]
    exact regular_two
private abbrev I := KoszulComplex.ideal ℤ (Fin 1 →₀ ℤ)
  (KoszulComplex.finsuppFunctional ℤ a)
private abbrev Q := ℤ ⧸ I
private lemma contained : I ≤ RingHom.ker (Int.castRingHom (ZMod 2)) := by
  change KoszulComplex.ideal ℤ (Fin 1 →₀ ℤ)
    (KoszulComplex.finsuppFunctional ℤ a) ≤ RingHom.ker (Int.castRingHom (ZMod 2))
  rw [KoszulComplex.finsuppIdeal_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change (2 : ZMod 2) = 0
  decide
private def desc : Q →+* ZMod 2 :=
  Ideal.Quotient.lift I (Int.castRingHom (ZMod 2)) (fun _ hx => contained hx)
private lemma one_ne_zero : (1 : Q) ≠ 0 := by
  intro h
  have bad := congrArg desc h
  rw [map_one, map_zero] at bad
  exact (by decide : (1 : ZMod 2) ≠ 0) bad
private lemma two_eq_zero : (2 : Q) = 0 := by
  have h2 : (2 : ℤ) ∈ I := by
    change (2 : ℤ) ∈ KoszulComplex.ideal ℤ (Fin 1 →₀ ℤ)
      (KoszulComplex.finsuppFunctional ℤ a)
    rw [KoszulComplex.finsuppIdeal_eq_span]
    exact Ideal.subset_span ⟨(0 : Fin 1), rfl⟩
  have h : Ideal.Quotient.mk I (2 : ℤ) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 h2
  simpa using h
example :
    Nonempty (ProjectiveResolution (ModuleCat.of ℤ (ULift.{0} Q))) ∧
      (1 : Q) ≠ 0 ∧ (2 : Q) = 0 := by
  exact ⟨⟨KoszulComplex.finsuppProjectiveResolutionOfFiniteIsWeaklyRegular ℤ a regular_all⟩,
    one_ne_zero, two_eq_zero⟩
end FinsuppResolutionTests
