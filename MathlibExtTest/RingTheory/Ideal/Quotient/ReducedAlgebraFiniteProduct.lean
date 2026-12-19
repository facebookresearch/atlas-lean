/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraFiniteProduct

/-!
# Consumer tests for reduction of finite products

Three heterogeneous factors carry different nilpotent perturbations and distinct scalar
coordinates. The empty family also has a comparison and inverse.
-/

open CategoryTheory CommAlgCat

private abbrev D := DualNumber ℤ
private abbrev DD := DualNumber D
private def factors : Option Bool → CommAlgCat ℤ
  | none => of ℤ D
  | some false => of ℤ DD
  | some true => of ℤ (ℤ × D)

private abbrev Family := (i : Option Bool) → factors i
private abbrev Residues := (i : Option Bool) → (reductionFunctor ℤ).obj (factors i)
private abbrev q (i : Option Bool) := Ideal.Quotient.mk (nilradical (factors i))
private abbrev qFamily := Ideal.Quotient.mk (nilradical Family)

private def scalars : Family
  | none => (2 : D)
  | some false => (3 : DD)
  | some true => ((5, 7) : ℤ × D)

private def changes : Family
  | none => (DualNumber.eps : D)
  | some false => (DualNumber.eps : DD)
  | some true => ((0, DualNumber.eps) : ℤ × D)

private def sample : Family := scalars + changes

private theorem changes_nilpotent (i : Option Bool) : IsNilpotent (changes i) := by
  cases i with
  | none => exact ⟨2, DualNumber.eps_pow_two⟩
  | some b =>
    cases b with
    | false => exact ⟨2, DualNumber.eps_pow_two⟩
    | true => exact ⟨2, Prod.ext (zero_pow (by decide)) DualNumber.eps_pow_two⟩

example (i : Option Bool) : changes i ≠ 0 := by
  cases i with
  | none =>
    intro h
    exact one_ne_zero (congrArg TrivSqZeroExt.snd h)
  | some b =>
    cases b with
    | false =>
      intro h
      exact one_ne_zero (congrArg TrivSqZeroExt.snd h)
    | true =>
      intro h
      exact one_ne_zero (congrArg (fun x : ℤ × D ↦ x.2.snd) h)

private def target : Residues
  | none => q none (2 : D)
  | some false => q (some false) (3 : DD)
  | some true => q (some true) ((5, 7) : ℤ × D)

private theorem target_eq (i : Option Bool) : target i = q i (scalars i) := by
  cases i with
  | none => rfl
  | some b => cases b <;> rfl

private theorem eq_classes (i : Option Bool) : q i (sample i) = q i (scalars i) := by
  have hz : q i (changes i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr (changes_nilpotent i))
  change q i (scalars i + changes i) = _
  rw [map_add, hz, add_zero]

private theorem forward : reductionFinitePiEquiv factors (qFamily sample) = target := by
  funext i
  exact (reductionFinitePiEquiv_mk factors sample i).trans
    ((eq_classes i).trans (target_eq i).symm)

private def observe (i : Option Bool) : (reductionFunctor ℤ).obj (factors i) ⟶ of ℤ ℤ :=
  match i with
  | none => reductionLift (ofHom (TrivSqZeroExt.fstHom ℤ ℤ ℤ))
  | some false => reductionLift (ofHom ((TrivSqZeroExt.fstHom ℤ ℤ ℤ).comp
      (TrivSqZeroExt.fstHom ℤ D D)))
  | some true => reductionLift (ofHom (AlgHom.fst ℤ ℤ D))

example :
    let y := reductionFinitePiEquiv factors (qFamily sample)
    observe none (y none) = 2 ∧ observe (some false) (y (some false)) = 3 ∧
      observe (some true) (y (some true)) = 5 := by
  dsimp only
  rw [forward]
  exact ⟨rfl, rfl, rfl⟩

example : (reductionFinitePiEquiv factors).symm target = qFamily sample := by
  have h : target = fun i ↦ q i (scalars i) := funext target_eq
  calc
    (reductionFinitePiEquiv factors).symm target = qFamily scalars :=
      (congrArg (reductionFinitePiEquiv factors).symm h).trans
        (reductionFinitePiEquiv_symm_mk factors scalars)
    _ = qFamily sample := (reductionFinitePi_mk_eq_iff factors scalars sample).2
      (fun i ↦ (eq_classes i).symm)

example (i : Option Bool) :
    reductionMap (ofHom (Pi.evalAlgHom ℤ (fun j ↦ factors j) i))
      ((reductionFinitePiEquiv factors).symm target) = q i (scalars i) :=
  (reductionMap_evalAlgHom_reductionFinitePiEquiv_symm factors target i).trans (target_eq i)

example (i : Option Bool) :
    reductionMap (ofHom (Pi.evalAlgHom ℤ (fun j ↦ factors j) i)) (qFamily sample) =
      q i (scalars i) := by
  have h := evalAlgHom_comp_reductionFinitePiEquiv factors i
  have he := congrArg (fun m : (Family ⧸ nilradical Family) →ₐ[ℤ] _ ↦ m (qFamily sample)) h
  exact he.symm.trans ((congrFun forward i).trans (target_eq i))

private abbrev emptyFamily : PEmpty.{2} → CommAlgCat ℤ := PEmpty.elim

example : (reductionFinitePiEquiv emptyFamily).symm 0 =
    Ideal.Quotient.mk (nilradical ((i : PEmpty.{2}) → emptyFamily i)) 0 := by
  rw [← reductionFinitePiEquiv_symm_mk emptyFamily 0]
  exact congrArg (reductionFinitePiEquiv emptyFamily).symm (funext fun i ↦ i.elim)
