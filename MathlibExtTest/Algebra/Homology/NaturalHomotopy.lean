/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import all MathlibExt.Algebra.Homology.NaturalHomotopy

/-! A homotopy on the native module cotensor reads a nonzero differential before and after
restriction along multiplication by two. -/

noncomputable section

open CategoryTheory Opposite MonoidalClosed HomologicalComplex
open CochainComplex.HomComplex

namespace NaturalHomotopyTests

private abbrev V := ModuleCat ℤ
private abbrev M : V := ModuleCat.of ℤ ℤ
private abbrev P : Vᵒᵖ ⥤ V := (internalHom (C := V)).flip.obj M
private abbrev point := op M

private def twice : M ⟶ M := ModuleCat.ofHom (2 • LinearMap.id)

private def step (i : ℤ) : P ⟶ P := if i = 0 then 𝟙 P else 0

private theorem step_sq (i : ℤ) : step i ≫ step (i + 1) = 0 := by
  by_cases hi : i = 0
  · subst i
    simp [step]
  · simp [step, hi]

private abbrev K : CochainComplex (Vᵒᵖ ⥤ V) ℤ := CochainComplex.of (fun _ ↦ P) step step_sq

private def operator (i j : ℤ) : K.X i ⟶ K.X j :=
  if i = 1 ∧ j = 0 then 𝟙 P else 0

private def endpoint : K ⟶ K := Homotopy.nullHomotopicMap operator

private abbrev E := complexOfFunctorsToFunctorToComplex (T := Vᵒᵖ) (V := V) (c := .up ℤ)

private def localHomotopy (t : Vᵒᵖ) :
    Homotopy ((E.map endpoint).app t) ((E.map (0 : K ⟶ K)).app t) where
  hom i j := (operator i j).app t
  zero i j hij := by
    have h : ¬ (i = 1 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      exact hij (by decide)
    change (operator i j).app t = 0
    simp [operator, h]
  comm i := by
    change (K.d i ((ComplexShape.up ℤ).next i)).app t ≫
        (operator ((ComplexShape.up ℤ).next i) i).app t +
        (operator i ((ComplexShape.up ℤ).prev i)).app t ≫
          (K.d ((ComplexShape.up ℤ).prev i) i).app t = _ + (0 : P.obj t ⟶ P.obj t)
    exact (add_zero _).symm

private def assembled : Homotopy endpoint 0 := homotopyOfEvaluations localHomotopy (by
  intro s t a i j
  exact (operator i j).naturality a)

private def input : P.obj point := ModuleCat.ofHom (3 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def read (f : P.obj point) (x : ℤ) : ℤ :=
  let g : M ⟶ M := f
  g x

private theorem read_param (f : P.obj point) (x : ℤ) :
    read (P.map twice.op f) x = read f (2 * x) := by
  have h : P.map twice.op = (MonoidalClosed.pre twice).app M := rfl
  exact (congrArg (fun k : P.obj point ⟶ P.obj point ↦ read (k f) x) h).trans (by
    unfold read
    rfl)

private def deltaAtZero : P ⟶ P := (δ (-1) 0 (Cochain.ofHomotopy assembled)).v 0 0 (by decide)

private theorem read_delta : deltaAtZero = 𝟙 P := by
  unfold deltaAtZero
  rw [δ_v (-1) 0 (by decide) _ 0 0 (by decide) (-1) 1 (by decide) (by decide)]
  simp only [Cochain.ofHomotopy, Cochain.mk_v, Int.negOnePow_zero, one_smul]
  have readOperator (i j : ℤ) : assembled.hom i j = operator i j := by
    apply NatTrans.ext
    funext t
    unfold assembled homotopyOfEvaluations localHomotopy
    rfl
  rw [readOperator, readOperator]
  change operator 0 (-1) ≫ K.d (-1) 0 + K.d 0 (0 + 1) ≫ operator 1 0 = _
  rw [show K.d 0 (0 + 1) = step 0 from CochainComplex.of_d (fun _ ↦ P) step 0]
  simp [operator, step]

example : read (deltaAtZero.app point input) 1 = 3 := by
  rw [read_delta]
  rfl

example : read (P.map twice.op (deltaAtZero.app point input)) 1 = 6 := by
  rw [read_param, read_delta]
  rfl

example : read (deltaAtZero.app point (P.map twice.op input)) 1 = 6 := by
  rw [read_delta]
  change read (P.map twice.op input) 1 = 6
  rw [read_param]
  rfl

end NaturalHomotopyTests
