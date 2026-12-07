/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
public import Mathlib.RingTheory.Idempotents

/-!
# Product algebras in relative spectra

At a stage of a relative spectrum, a point with source algebra `A × B` determines an idempotent
by evaluation at `(1,0)`. The remaining data are points of `A` and `B` in the two quotient
factors of the stage ring. Reconstruction uses the native algebra splitting of that ring.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Limits
open scoped AddMonObj MonObj RingObj CommRingObj

namespace CategoryTheory.WeilSpectrum

universe u v uk wa wb s t

section Algebra

variable {k : Type uk} [CommRing k] {A : Type wa} [CommRing A] [Algebra k A]
  {B : Type wb} [CommRing B] [Algebra k B] {S : Type s} [CommRing S] [Algebra k S]

local notation "L(" e ")" => S ⧸ Ideal.span ({1 - e} : Set S)
local notation "D(" e ")" => S ⧸ Ideal.span ({e} : Set S)
local notation "qL(" e ")" => Ideal.Quotient.mkₐ k (Ideal.span ({1 - e} : Set S))
local notation "qD(" e ")" => Ideal.Quotient.mkₐ k (Ideal.span ({e} : Set S))

/-- Split at an idempotent using the quotients by its complement and by itself, in that order. -/
def splitIdempotentFactors (e : {x : S // IsIdempotentElem x}) :
    S ≃ₐ[k] L(e.val) × D(e.val) :=
  AlgEquiv.prodQuotientOfIsIdempotentElem k e.property.one_sub e.property (by simp)
    e.property.one_sub_mul_self

/-- The data of a product-algebra point at a scalar algebra: an idempotent and one algebra
point in each complementary quotient factor. -/
abbrev ProductAlgPointData (k : Type uk) [CommRing k] (A : Type wa) [CommRing A] [Algebra k A]
    (B : Type wb) [CommRing B] [Algebra k B] (S : Type s) [CommRing S] [Algebra k S] :=
  Σ e : {x : S // IsIdempotentElem x},
    (A →ₐ[k] (S ⧸ Ideal.span ({1 - e.val} : Set S))) ×
      (B →ₐ[k] (S ⧸ Ideal.span ({e.val} : Set S)))

private theorem qD_zero (e : S) : qD(e) e = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self e)

private theorem qL_one (e : S) : qL(e) e = 1 := by
  have h : qL(e) (1 - e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (1 - e))
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h.symm

/-- The idempotent obtained by evaluating an algebra map at the first-factor unit. -/
def marker (f : A × B →ₐ[k] S) : {x : S // IsIdempotentElem x} :=
  ⟨f (1, 0), by
    change f (1, 0) * f (1, 0) = f (1, 0)
    rw [← map_mul]
    congr 1
    simp⟩

private theorem complementary_marker (f : A × B →ₐ[k] S) : f (0, 1) = 1 - (marker f).val := by
  apply eq_sub_of_add_eq
  change f (0, 1) + f (1, 0) = 1
  rw [← map_add, show (0, 1) + (1, 0) = (1 : A × B) by ext <;> simp, map_one]

/-- The algebra maps with specified image of the first-factor unit. -/
abbrev ProductPointFiber (e : {x : S // IsIdempotentElem x}) :=
  {f : A × B →ₐ[k] S // marker f = e}

/-- The first factor map after quotienting by the complementary idempotent. -/
def leftFactor (e : {x : S // IsIdempotentElem x})
    (f : ProductPointFiber (k := k) (A := A) (B := B) e) : A →ₐ[k] L(e.val) :=
  AlgHom.liftOfSurjective (AlgHom.fst k A B) (fun a ↦ ⟨(a, 0), rfl⟩)
    ((qL(e.val)).comp f.val) (by
      intro x hx
      change x.1 = 0 at hx
      change qL(e.val) (f.val x) = 0
      have he : (marker f.val).val = e.val := congrArg Subtype.val f.property
      rw [show x = (0, 1) * x by ext <;> simp [hx], map_mul, map_mul, complementary_marker, he]
      have h : qL(e.val) (1 - e.val) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      rw [h, zero_mul])

/-- The second factor map after quotienting by the first idempotent. -/
def rightFactor (e : {x : S // IsIdempotentElem x})
    (f : ProductPointFiber (k := k) (A := A) (B := B) e) : B →ₐ[k] D(e.val) :=
  AlgHom.liftOfSurjective (AlgHom.snd k A B) (fun b ↦ ⟨(0, b), rfl⟩)
    ((qD(e.val)).comp f.val) (by
      intro x hx
      change x.2 = 0 at hx
      change qD(e.val) (f.val x) = 0
      have he : f.val (1, 0) = e.val := congrArg Subtype.val f.property
      rw [show x = (1, 0) * x by ext <;> simp [hx], map_mul, map_mul, he, qD_zero, zero_mul])

private theorem leftFactor_at (e : {x : S // IsIdempotentElem x})
    (f : ProductPointFiber (k := k) (A := A) (B := B) e) (x : A × B) :
    leftFactor e f x.1 = qL(e.val) (f.val x) :=
  AlgHom.liftOfSurjective_apply (AlgHom.fst k A B) _ _ _ x

private theorem rightFactor_at (e : {x : S // IsIdempotentElem x})
    (f : ProductPointFiber (k := k) (A := A) (B := B) e) (x : A × B) :
    rightFactor e f x.2 = qD(e.val) (f.val x) :=
  AlgHom.liftOfSurjective_apply (AlgHom.snd k A B) _ _ _ x

/-- Assemble two factor maps by the inverse of the native stage splitting. -/
def assemble (e : {x : S // IsIdempotentElem x})
    (p : (A →ₐ[k] L(e.val)) × (B →ₐ[k] D(e.val))) : A × B →ₐ[k] S :=
  (splitIdempotentFactors (k := k) e).symm.toAlgHom.comp
    ((p.1.comp (AlgHom.fst k A B)).prod (p.2.comp (AlgHom.snd k A B)))

private theorem assemble_split (e : {x : S // IsIdempotentElem x})
    (p : (A →ₐ[k] L(e.val)) × (B →ₐ[k] D(e.val))) (x : A × B) :
    splitIdempotentFactors (k := k) e (assemble e p x) = (p.1 x.1, p.2 x.2) :=
  (splitIdempotentFactors (k := k) e).apply_symm_apply _

/-- With the idempotent fixed, the fiber of product maps is the pair of quotient-factor maps. -/
def fiberEquiv (e : {x : S // IsIdempotentElem x}) :
    ProductPointFiber (k := k) (A := A) (B := B) e ≃ (A →ₐ[k] L(e.val)) × (B →ₐ[k] D(e.val)) where
  toFun f := (leftFactor e f, rightFactor e f)
  invFun p := ⟨assemble e p, Subtype.ext (by
    change assemble e p (1, 0) = e.val
    apply (splitIdempotentFactors (k := k) e).injective
    rw [assemble_split]
    apply Prod.ext
    · exact (map_one p.1).trans (qL_one e.val).symm
    · exact (map_zero p.2).trans (qD_zero e.val).symm)⟩
  left_inv f := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    apply (splitIdempotentFactors (k := k) e).injective
    exact (assemble_split e (leftFactor e f, rightFactor e f) x).trans
      (Prod.ext (leftFactor_at e f x) (rightFactor_at e f x))
  right_inv p := by
    apply Prod.ext <;> apply AlgHom.ext
    · intro a
      refine (leftFactor_at e _ (a, 0)).trans ?_
      exact congrArg _root_.Prod.fst (assemble_split e p (a, 0))
    · intro b
      refine (rightFactor_at e _ (0, b)).trans ?_
      exact congrArg _root_.Prod.snd (assemble_split e p (0, b))

/-- A product-algebra map is equivalent to its idempotent and the two factor maps. -/
def productAlgPointEquiv : (A × B →ₐ[k] S) ≃ ProductAlgPointData k A B S :=
  (Equiv.sigmaFiberEquiv (marker (k := k) (A := A) (B := B) (S := S))).symm.trans
    (Equiv.sigmaCongrRight fiberEquiv)

/-- The idempotent is the image of the first-factor unit `(1,0)`. -/
theorem productAlgPointEquiv_marker (f : A × B →ₐ[k] S) :
    (productAlgPointEquiv f).1.val = f (1, 0) := rfl

/-- The first point evaluates `f(a,0)` in the quotient by the complement of the idempotent. -/
theorem productAlgPointEquiv_left (f : A × B →ₐ[k] S) (a : A) :
    (productAlgPointEquiv f).2.1 a = qL(f (1, 0)) (f (a, 0)) :=
  leftFactor_at (marker f) ⟨f, rfl⟩ (a, 0)

/-- The second point evaluates `f(0,b)` in the quotient by the idempotent. -/
theorem productAlgPointEquiv_right (f : A × B →ₐ[k] S) (b : B) :
    (productAlgPointEquiv f).2.2 b = qD(f (1, 0)) (f (0, b)) :=
  rightFactor_at (marker f) ⟨f, rfl⟩ (0, b)

/-- Reconstruction applies the inverse of the native splitting to the two evaluated points. -/
theorem productAlgPointEquiv_symm_apply (p : ProductAlgPointData k A B S) (a : A) (b : B) :
    productAlgPointEquiv.symm p (a, b) =
      (splitIdempotentFactors (k := k) p.1).symm (p.2.1 a, p.2.2 b) := rfl

variable {T : Type t} [CommRing T] [Algebra k T]

/-- The native map of principal quotients when an algebra map sends one marker to the other. -/
def factorQuotientMap (m : S →ₐ[k] T) (e : S) (e' : T) (h : m e = e') :
    (S ⧸ Ideal.span ({e} : Set S)) →ₐ[k] (T ⧸ Ideal.span ({e'} : Set T)) :=
  Ideal.quotientMapₐ (Ideal.span ({e'} : Set T)) m (by
    rw [Ideal.span_le]
    intro x hx
    change m x ∈ Ideal.span ({e'} : Set T)
    rw [Set.mem_singleton_iff.mp hx, h]
    exact Ideal.mem_span_singleton_self e')

/-- Map the idempotent and restrict both factor points along the induced quotient maps. -/
def mapProductAlgPointData (m : S →ₐ[k] T) (p : ProductAlgPointData k A B S) :
    ProductAlgPointData k A B T :=
  ⟨⟨m p.1.val, p.1.property.map m⟩,
    (factorQuotientMap m (1 - p.1.val) (1 - m p.1.val) (by simp)).comp p.2.1,
    (factorQuotientMap m p.1.val (m p.1.val) rfl).comp p.2.2⟩

/-- Classifying the postcomposite gives the images of the idempotent and both factor points. -/
theorem productAlgPointEquiv_natural (m : S →ₐ[k] T) (f : A × B →ₐ[k] S) :
    productAlgPointEquiv (m.comp f) = mapProductAlgPointData m (productAlgPointEquiv f) := by
  refine Sigma.ext ?_ ?_
  · rfl
  apply heq_of_eq
  apply Prod.ext <;> apply AlgHom.ext
  · intro a
    change (productAlgPointEquiv (m.comp f)).2.1 a =
      factorQuotientMap m (1 - f (1, 0)) (1 - m (f (1, 0))) (by simp)
        ((productAlgPointEquiv f).2.1 a)
    rw [productAlgPointEquiv_left, productAlgPointEquiv_left]
    rfl
  · intro b
    change (productAlgPointEquiv (m.comp f)).2.2 b =
      factorQuotientMap m (f (1, 0)) (m (f (1, 0))) rfl ((productAlgPointEquiv f).2.2 b)
    rw [productAlgPointEquiv_right, productAlgPointEquiv_right]
    rfl

end Algebra

section Relative

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {k : Type uk} [CommRing k] (scalars : k →+* (𝟙_ C ⟶ R))
variable (A : Type wa) [CommRing A] [Algebra k A] (B : Type wb) [CommRing B] [Algebra k B]

/-- The idempotent and quotient-factor data in the actual generalized-element ring of a stage. -/
abbrev ProductPointData (T : C) : Type _ := by
  letI := PolynomialLocus.scalarAlgebra R scalars T
  exact ProductAlgPointData k A B (T ⟶ R)

/-- The actual generalized points of the relative spectrum of a product algebra are classified
by the two factor points in the idempotent splitting of the stage ring. -/
def productPointEquiv (T : C) :
    PointHom scalars (A × B) T ≃ ProductPointData scalars A B T := by
  letI := PolynomialLocus.scalarAlgebra R scalars T
  exact productAlgPointEquiv

/-- Restriction of the actual relative-spectrum points transports the idempotent and both
factor maps by the induced maps of stage quotients. -/
theorem productPointEquiv_restrict {T U : C} (f : U ⟶ T) (p : PointHom scalars (A × B) T) :
    letI := PolynomialLocus.scalarAlgebra R scalars T
    letI := PolynomialLocus.scalarAlgebra R scalars U
    productPointEquiv scalars A B U ((presheaf scalars (A × B)).map f.op p) =
      mapProductAlgPointData (PolynomialLocus.scalarRestriction R scalars f)
        (productPointEquiv scalars A B T p) := by
  let := PolynomialLocus.scalarAlgebra R scalars T
  let := PolynomialLocus.scalarAlgebra R scalars U
  exact productAlgPointEquiv_natural (PolynomialLocus.scalarRestriction R scalars f) p

end Relative

end CategoryTheory.WeilSpectrum
