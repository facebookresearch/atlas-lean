/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumFreePolynomial
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Tactic.NormNum

/-!
# A mixed substitution on a represented free polynomial spectrum

The two Boolean inputs `(2, 3)` and `(5, 7)` to a two-variable substitution give
`(19, 35)` and `(98, 174)`. The spectrum and polynomial maps are evaluated on the actual
product coordinates; restriction to either Boolean point retains the corresponding pair.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite
open scoped CommRingObj RingObj

namespace WeilSpectrumFreePolynomialTests

open WeilSpectrum

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev scalars := Int.castRingHom (𝟙_ (Type 0) ⟶ ℤ)
private abbrev Free := MvPolynomial (Fin 2) ℤ
private abbrev family : Fin 2 → Type := fun _ ↦ ℤ
private abbrev Plane := ∏ᶜ family
private abbrev projection (i : Fin 2) : Plane ⟶ ℤ := Pi.π family i
private abbrev representation := mvPolynomialRepresentableBy scalars (Fin 2)

private def polynomials (i : Fin 2) : Free :=
  if i = 0 then
    MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.X 0 ^ 2 + MvPolynomial.C 3
  else
    MvPolynomial.C 4 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C 3 * MvPolynomial.X 0 * MvPolynomial.X 1

private abbrev substitution : Free →ₐ[ℤ] Free := MvPolynomial.bind₁ polynomials
private abbrev spectrumMap : Plane ⟶ Plane := map representation representation substitution
private abbrev polynomialMap : Plane ⟶ Plane := PolynomialLocus.tupleMap ℤ scalars polynomials

private def inputCoord (i : Fin 2) : Bool ⟶ ℤ := ↾fun b ↦
  if i = 0 then (if b then 5 else 2) else (if b then 7 else 3)

private abbrev input : Bool ⟶ Plane := Pi.lift inputCoord
private def select (b : Bool) : PUnit ⟶ Bool := ↾fun _ ↦ b
private def expected (b : Bool) : ℤ × ℤ := if b then (98, 174) else (19, 35)

private def evalAt {T : Type} (t : T) :
    letI := PolynomialLocus.scalarAlgebra ℤ scalars T
    (T ⟶ ℤ) →ₐ[ℤ] ℤ := by
  letI := PolynomialLocus.scalarAlgebra ℤ scalars T
  let ev : (T ⟶ ℤ) →+* ℤ :=
    { toFun := fun f ↦ f t
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact { ev with
    commutes' := fun a ↦ DFunLike.congr_fun
      (Subsingleton.elim (ev.comp (algebraMap ℤ (T ⟶ ℤ))) (algebraMap ℤ ℤ)) a }

private theorem read_eval {T : Type} (t : T) (x : Fin 2 → (T ⟶ ℤ)) (p : Free) :
    PolynomialLocus.eval ℤ scalars p x t = MvPolynomial.aeval (fun i ↦ x i t) p := by
  let := PolynomialLocus.scalarAlgebra ℤ scalars T
  exact MvPolynomial.comp_aeval_apply x (evalAt t) p

private theorem read_spectrum {T : Type} (x : T ⟶ Plane) (t : T) (i : Fin 2) :
    ((x ≫ spectrumMap) ≫ projection i) t =
      MvPolynomial.aeval (fun j ↦ (x ≫ projection j) t) (polynomials i) := by
  let := PolynomialLocus.scalarAlgebra ℤ scalars T
  have h := congrArg (fun f : PointHom scalars Free T ↦ f (MvPolynomial.X i))
    (homEquiv_comp_map representation representation substitution x)
  change MvPolynomial.aeval (fun j ↦ (x ≫ spectrumMap) ≫ projection j) (MvPolynomial.X i) =
    MvPolynomial.aeval (fun j ↦ x ≫ projection j) (substitution (MvPolynomial.X i)) at h
  rw [MvPolynomial.aeval_X, MvPolynomial.bind₁_X_right] at h
  exact (congrArg (fun f : T ⟶ ℤ ↦ f t) h).trans (read_eval t _ _)

private theorem read_polynomial {T : Type} (x : T ⟶ Plane) (t : T) (i : Fin 2) :
    ((x ≫ polynomialMap) ≫ projection i) t =
      MvPolynomial.aeval (fun j ↦ (x ≫ projection j) t) (polynomials i) := by
  rw [Category.assoc]
  exact (congrArg (fun f : T ⟶ ℤ ↦ f t)
    (PolynomialLocus.comp_tupleMap_π ℤ scalars polynomials x i)).trans (read_eval t _ _)

private theorem expected_eval (b : Bool) :
    (MvPolynomial.aeval (fun i ↦ inputCoord i b) (polynomials 0),
      MvPolynomial.aeval (fun i ↦ inputCoord i b) (polynomials 1)) = expected b := by
  cases b <;>
    norm_num [polynomials, inputCoord, expected, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

private def readPair {T : Type} (x : T ⟶ Plane) (t : T) : ℤ × ℤ :=
  ((x ≫ projection 0) t, (x ≫ projection 1) t)

private theorem read_both {S : Type} (q : S ⟶ Bool) (s : S) :
    readPair ((q ≫ input) ≫ spectrumMap) s = expected (q s) ∧
      readPair ((q ≫ input) ≫ polynomialMap) s = expected (q s) := by
  have h (i : Fin 2) : ((q ≫ input) ≫ projection i) s = inputCoord i (q s) := by
    rw [Category.assoc, Pi.lift_comp_π]
    rfl
  constructor
  · simpa only [readPair, read_spectrum, h] using expected_eval (q s)
  · simpa only [readPair, read_polynomial, h] using expected_eval (q s)

/-- The actual spectrum map and the polynomial tuple map have the same independently
computed nonconstant values on the Boolean stage. -/
example (b : Bool) : readPair (input ≫ spectrumMap) b = expected b ∧
    readPair (input ≫ polynomialMap) b = expected b := by
  have hb : (𝟙 Bool) b = b := rfl
  simpa only [Category.id_comp, hb] using read_both (𝟙 Bool) b

/-- The same two maps, after the nonidentity restriction to a Boolean point, retain the two
coordinates of the corresponding pair. -/
example (b : Bool) : readPair ((select b ≫ input) ≫ spectrumMap) PUnit.unit = expected b ∧
    readPair ((select b ≫ input) ≫ polynomialMap) PUnit.unit = expected b :=
  read_both (select b) PUnit.unit

private def algebraPoint : PointHom scalars Free Bool := by
  letI := PolynomialLocus.scalarAlgebra ℤ scalars Bool
  exact MvPolynomial.aeval inputCoord

/-- The inverse bijection reconstructs the actual product assignment from the given free
algebra point by reading each generator, including both different Boolean inputs. -/
example (b : Bool) : readPair (representation.homEquiv.symm algebraPoint) b =
    (if b then (5, 7) else (2, 3)) := by
  let := PolynomialLocus.scalarAlgebra ℤ scalars Bool
  have h (i : Fin 2) : (representation.homEquiv.symm algebraPoint ≫ projection i) b =
      inputCoord i b := by
    change (Pi.lift (fun j ↦ algebraPoint (MvPolynomial.X j)) ≫ projection i) b = _
    rw [Pi.lift_comp_π]
    exact congrArg (fun f : Bool ⟶ ℤ ↦ f b) (MvPolynomial.aeval_X inputCoord i)
  simp only [readPair, h]
  cases b <;> rfl

private abbrev substPoint {T : Type} (p : PointHom scalars Free T) : PointHom scalars Free T :=
  (((presheafFunctor scalars).map (CommAlgCat.ofHom substitution).op).app (op T)) p

private def readPoint {T : Type} (p : PointHom scalars Free T) (t : T) : ℤ × ℤ :=
  (p (MvPolynomial.X 0) t, p (MvPolynomial.X 1) t)

/-- In the actual spectrum presheaf, substitution before or after restriction gives the
same explicitly evaluated pair of generator images. -/
example (b : Bool) :
    let restrict := (presheaf scalars Free).map (select b).op
    readPoint (restrict (substPoint algebraPoint)) PUnit.unit = expected b ∧
      readPoint (substPoint (restrict algebraPoint)) PUnit.unit = expected b := by
  dsimp only
  let := PolynomialLocus.scalarAlgebra ℤ scalars Bool
  have h (i : Fin 2) : algebraPoint (substitution (MvPolynomial.X i)) b =
      MvPolynomial.aeval (fun j ↦ inputCoord j b) (polynomials i) := by
    rw [MvPolynomial.bind₁_X_right]
    exact read_eval b _ _
  have hg : (algebraPoint (substitution (MvPolynomial.X 0)) b,
      algebraPoint (substitution (MvPolynomial.X 1)) b) = expected b := by
    rw [h, h]
    exact expected_eval b
  exact ⟨hg, hg⟩

end WeilSpectrumFreePolynomialTests
