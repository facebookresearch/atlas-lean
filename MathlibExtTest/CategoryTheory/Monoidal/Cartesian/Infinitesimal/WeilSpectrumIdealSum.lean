/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumQuotientKernel
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
meta import Mathlib.Tactic.NormNum

/-!
For two independent polynomial relations, the point on the sum quotient has a
whole image along each quotient path. Other points satisfy just one of the relations.
-/

noncomputable section

open CategoryTheory WeilSpectrum MonoidalCategory Opposite
open scoped RingObj CommRingObj

namespace MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumIdealSum

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def scalars : ℚ →+* (𝟙_ (Type 0) ⟶ ℚ) where
  toFun a := ↾fun _ ↦ a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev A := MvPolynomial Bool ℚ
private abbrev x : A := MvPolynomial.X false
private abbrev y : A := MvPolynomial.X true
private def relI : A := x * (x - 1)
private def relJ : A := y * (y - 2)
private def I : Ideal A := Ideal.span {relI}
private def J : Ideal A := Ideal.span {relJ}
private abbrev S : Ideal A := I ⊔ J
private abbrev Point (B : Type) [CommRing B] [Algebra ℚ B] := PointHom scalars B Bool
private abbrev mk (K : Ideal A) := Ideal.Quotient.mkₐ ℚ K

private def polynomialAt (v : Bool → Bool → ℚ) : Point A :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  MvPolynomial.aeval (fun i ↦ ↾v i)

private theorem generator (v : Bool → Bool → ℚ) (i : Bool) :
    polynomialAt v (MvPolynomial.X i) = ↾v i := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact MvPolynomial.aeval_X (fun j ↦ ↾v j) i

private def evalAt (t : Bool) : (Bool ⟶ ℚ) →+* ℚ where
  toFun f := f t
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem readI (v : Bool → Bool → ℚ) (t : Bool) :
    polynomialAt v relI t = v false t * (v false t - 1) := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  let φ : A →+* ℚ := (evalAt t).comp (polynomialAt v).toRingHom
  change φ (x * (x - 1)) = _
  rw [map_mul, map_sub, map_one]
  have h : φ x = v false t := ConcreteCategory.congr_hom (generator v false) t
  rw [h]

private theorem readJ (v : Bool → Bool → ℚ) (t : Bool) :
    polynomialAt v relJ t = v true t * (v true t - 2) := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  let φ : A →+* ℚ := (evalAt t).comp (polynomialAt v).toRingHom
  change φ (y * (y - 2)) = _
  rw [map_mul, map_sub, map_ofNat]
  have h : φ y = v true t := ConcreteCategory.congr_hom (generator v true) t
  rw [h]

private theorem span_kills (p : Point A) (a : A) (ha : p a = 0) :
    ∀ r ∈ Ideal.span ({a} : Set A), p r = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have h : Ideal.span ({a} : Set A) ≤ RingHom.ker p.toRingHom := by
    apply Ideal.span_le.mpr
    rintro r hr
    obtain rfl := Set.mem_singleton_iff.mp hr
    exact ha
  exact fun r hr ↦ h hr

private def both (i t : Bool) : ℚ :=
  if i then (if t then 0 else 2) else (if t then 1 else 0)
private def iOnly (i t : Bool) : ℚ := if i then (if t then 4 else 3) else both i t
private def jOnly (i t : Bool) : ℚ := if i then both i t else (if t then 3 else 2)

private theorem killsBoth (r : A) (hr : r ∈ S) : polynomialAt both r = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have hi : polynomialAt both relI = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    refine (readI both t).trans ?_
    change both false t * (both false t - 1) = (0 : ℚ)
    cases t <;> norm_num [both]
  have hj : polynomialAt both relJ = 0 := by
    apply ConcreteCategory.hom_ext
    intro t
    refine (readJ both t).trans ?_
    change both true t * (both true t - 2) = (0 : ℚ)
    cases t <;> norm_num [both]
  have hI : I ≤ RingHom.ker (polynomialAt both).toRingHom := span_kills _ _ hi
  have hJ : J ≤ RingHom.ker (polynomialAt both).toRingHom := span_kills _ _ hj
  exact sup_le hI hJ hr

private theorem killsI (r : A) (hr : r ∈ I) : polynomialAt iOnly r = 0 := by
  refine span_kills _ _ ?_ r hr
  apply ConcreteCategory.hom_ext
  intro t
  refine (readI iOnly t).trans ?_
  change iOnly false t * (iOnly false t - 1) = (0 : ℚ)
  cases t <;> norm_num [iOnly, both]

private theorem killsJ (r : A) (hr : r ∈ J) : polynomialAt jOnly r = 0 := by
  refine span_kills _ _ ?_ r hr
  apply ConcreteCategory.hom_ext
  intro t
  refine (readJ jOnly t).trans ?_
  change jOnly true t * (jOnly true t - 2) = (0 : ℚ)
  cases t <;> norm_num [jOnly, both]

private def liftPoint (K : Ideal A) (p : Point A) (h : ∀ r ∈ K, p r = 0) : Point (A ⧸ K) :=
  letI := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  Ideal.Quotient.liftₐ K p h

private theorem lift_mk (K : Ideal A) (p : Point A) (h : ∀ r ∈ K, p r = 0) (a : A) :
    liftPoint K p h (mk K a) = p a := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp K p h) a

private abbrev sumPoint := liftPoint S (polynomialAt both) killsBoth
private abbrev image (K : Ideal A) (p : Point (A ⧸ K)) : Point A :=
  (quotientPresheafMap scalars K).app (op Bool) p
private abbrev factor (K : Ideal A) (h : K ≤ S) := Ideal.Quotient.factorₐ ℚ h
private abbrev along (K : Ideal A) (h : K ≤ S) : Point (A ⧸ K) :=
  ((presheafFunctor scalars).map (CommAlgCat.ofHom (factor K h)).op).app (op Bool) sumPoint

private theorem along_read (K : Ideal A) (h : K ≤ S) (a : A) :
    (image K (along K h) : Point A) a = polynomialAt both a := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  change sumPoint (factor K h (mk K a)) = _
  have hm : factor K h (mk K a) = mk S a :=
    AlgHom.congr_fun (Ideal.Quotient.factorₐ_comp_mk ℚ h) a
  exact (congrArg sumPoint hm).trans (lift_mk S (polynomialAt both) killsBoth a)

/-- The two whole ambient images are computed along their respective quotient factors. -/
example : image I (along I le_sup_left) = polynomialAt both ∧
    image J (along J le_sup_right) = polynomialAt both := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  exact ⟨AlgHom.ext (along_read I le_sup_left), AlgHom.ext (along_read J le_sup_right)⟩

private def read (p : Point A) : ℚ × ℚ × ℚ × ℚ :=
  (p x false, p x true, p y false, p y true)

example : read (image I (along I le_sup_left)) = (0, 1, 2, 0) := by
  have hx := (along_read I le_sup_left x).trans (generator both false)
  have hy := (along_read I le_sup_left y).trans (generator both true)
  exact congrArg₂ (fun f g : Bool ⟶ ℚ ↦ (f false, f true, g false, g true)) hx hy

example : read (image J (along J le_sup_right)) = (0, 1, 2, 0) := by
  have hx := (along_read J le_sup_right x).trans (generator both false)
  have hy := (along_read J le_sup_right y).trans (generator both true)
  exact congrArg₂ (fun f g : Bool ⟶ ℚ ↦ (f false, f true, g false, g true)) hx hy

private theorem no_preimage (K : Ideal A) (p : Point A) (a : A) (ha : a ∈ K)
    (t : Bool) (hn : p a t ≠ 0) : ¬ ∃ q : Point (A ⧸ K), image K q = p := by
  rintro ⟨q, hq⟩
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  have killed : mk K a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h := congrArg (fun v : Point A ↦ v a t) hq
  change q (mk K a) t = p a t at h
  rw [killed, map_zero] at h
  exact hn h.symm

private theorem read_i_only : polynomialAt iOnly relJ false = 3 :=
  (readJ iOnly false).trans (by norm_num [iOnly])
private theorem read_j_only : polynomialAt jOnly relI true = 6 :=
  (readI jOnly true).trans (by norm_num [jOnly])

/-- The ideals are incomparable: each relation survives in a point killing the other ideal. -/
example : ¬ I ≤ J ∧ ¬ J ≤ I := by
  constructor
  · intro h
    have hi := killsJ relI (h (Ideal.mem_span_singleton_self relI))
    have hz := ConcreteCategory.congr_hom hi true
    exact (by decide : (6 : ℚ) ≠ 0) (read_j_only.symm.trans hz)
  · intro h
    have hj := killsI relJ (h (Ideal.mem_span_singleton_self relJ))
    have hz := ConcreteCategory.congr_hom hj false
    exact (by decide : (3 : ℚ) ≠ 0) (read_i_only.symm.trans hz)

example : (∃ q : Point (A ⧸ I), image I q = polynomialAt iOnly) ∧
    ¬ ∃ q : Point (A ⧸ J), image J q = polynomialAt iOnly := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  refine ⟨⟨liftPoint I (polynomialAt iOnly) killsI, ?_⟩, ?_⟩
  · apply AlgHom.ext
    intro a
    change liftPoint I (polynomialAt iOnly) killsI (mk I a) = _
    exact lift_mk I _ _ a
  · exact no_preimage J _ relJ (Ideal.mem_span_singleton_self relJ) false
      (fun hz ↦ (by decide : (3 : ℚ) ≠ 0) (read_i_only.symm.trans hz))

example : (∃ q : Point (A ⧸ J), image J q = polynomialAt jOnly) ∧
    ¬ ∃ q : Point (A ⧸ I), image I q = polynomialAt jOnly := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars Bool
  refine ⟨⟨liftPoint J (polynomialAt jOnly) killsJ, ?_⟩, ?_⟩
  · apply AlgHom.ext
    intro a
    change liftPoint J (polynomialAt jOnly) killsJ (mk J a) = _
    exact lift_mk J _ _ a
  · exact no_preimage I _ relI (Ideal.mem_span_singleton_self relI) true
      (fun hz ↦ (by decide : (6 : ℚ) ≠ 0) (read_j_only.symm.trans hz))

end MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrumIdealSum
