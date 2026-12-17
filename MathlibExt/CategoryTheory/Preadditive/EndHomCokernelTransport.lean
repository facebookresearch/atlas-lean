/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomCoimageObjects

/-!
# Actual target transport of end-Hom cokernels

The actual module cokernel of a postcomposition operator is its Hom group
modulo the original operator range. An additive target functor sends that
range into the target range and therefore induces the native quotient map.
Fullness supplies actual target Hom preimages; together with faithfulness
it reflects quotient zero and earns a quotient equivalence.

This is the integer-module cokernel of the Hom operator, not an assumed
abelian-category cokernel of the original endomorphism. Its actual module
object is zero exactly when the original Hom operator is surjective.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE uD vD

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : E ⥤ D) [H.Additive] {X Y : E}

/-- **The actual end-Hom cokernel is the native range quotient.**
For \(e\in\operatorname{End}(Y)\), the module is
\(\operatorname{Hom}(X,Y)/\operatorname{range}P_e\), over the canonical integers.

Source: derived here. -/
abbrev Cokernel (X : E) (e : End Y) := (X ⟶ Y) ⧸ (postOperator X e).range

/-- **The actual target functor induces the Hom-operator cokernel map.**
The map sends \([f]\) to \([H(f)]\) modulo the actual target operator range.

**Context.** Original operator intertwining sends every retained source
range witness to a target range witness, proving native quotient well-definedness.

Source: derived here. -/
def targetCokernelMap (X : E) (e : End Y) :
    Cokernel X e →ₗ[ℤ] Cokernel (H.obj X) (H.mapEndRingHom Y e) :=
  (postOperator X e).range.mapQ (postOperator (H.obj X) (H.mapEndRingHom Y e)).range
    (H.mapLinearMap ℤ) (by
      rintro f ⟨g, hg⟩
      refine ⟨H.map g, ?_⟩
      change postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map g) = H.map f
      rw [← map_postOperator, hg])

/-- **Cokernel transport retains the original target Hom image.**
For \(f:X\to Y\), the value of \([f]\) is the native target class \([H(f)]\).

Source: derived here. -/
@[simp] theorem targetCokernelMap_mk (e : End Y) (f : X ⟶ Y) :
    targetCokernelMap H X e (Submodule.Quotient.mk f) = Submodule.Quotient.mk (H.map f) := rfl

/-- **Full faithfulness reflects zero in the actual Hom-operator cokernel.**
For a full faithful \(H\), one has \(Q_H(q)=0\iff q=0\).

**Context.** Fullness lifts the actual target range Hom witness to a
source Hom map; faithfulness then reflects the original operator equation.
Faithfulness alone is not used as a target-range lifting premise.

Source: derived here. -/
theorem targetCokernelMap_zero_iff [H.Full] [H.Faithful] (e : End Y) (q : Cokernel X e) :
    targetCokernelMap H X e q = 0 ↔ q = 0 := by
  obtain ⟨f, rfl⟩ := (postOperator X e).range.mkQ_surjective q
  rw [targetCokernelMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨H.preimage g, ?_⟩
    apply H.map_injective
    change H.map (postOperator X e (H.preimage g)) = H.map f
    rw [map_postOperator, H.map_preimage, hg]
  · rintro ⟨g, hg⟩
    refine ⟨H.map g, ?_⟩
    change postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map g) = H.map f
    rw [← map_postOperator, hg]

/-- **Full faithfulness makes the actual cokernel transport injective.**
The native map \([f]\mapsto[H(f)]\) is injective under the stated actual functor properties.

**Context.** Integer-linear subtraction and proved quotient zero reflection
give this result, without an expected cokernel comparison isomorphism.

Source: derived here. -/
theorem targetCokernelMap_injective [H.Full] [H.Faithful] (e : End Y) :
    Function.Injective (targetCokernelMap H X e) := by
  intro q q' h
  apply sub_eq_zero.mp
  apply (targetCokernelMap_zero_iff H e (q - q')).mp
  rw [map_sub, h, sub_self]

/-- **Fullness supplies actual Hom representatives for cokernel transport.**
If \(H\) is full, then \(Q_H\) is surjective.

**Context.** The native quotient projection and actual source preimage
of the target Hom representative supply the lift; no natural coefficient lift is assumed.

Source: derived here. -/
theorem targetCokernelMap_surjective [H.Full] (e : End Y) :
    Function.Surjective (targetCokernelMap H X e) := by
  intro q
  obtain ⟨f, rfl⟩ := (postOperator (H.obj X) (H.mapEndRingHom Y e)).range.mkQ_surjective q
  refine ⟨Submodule.Quotient.mk (H.preimage f), ?_⟩
  rw [targetCokernelMap_mk, H.map_preimage]

/-- **An actual full faithful target functor earns a cokernel equivalence.**
The equivalence has native forward map \([f]\mapsto[H(f)]\).

**Context.** Its two bijectivity properties have been proved from actual
Hom lifts and faithfulness. The native linear-equivalence constructor is reused.

Source: derived here. -/
def targetCokernelEquiv [H.Full] [H.Faithful] (X : E) (e : End Y) :
    Cokernel X e ≃ₗ[ℤ] Cokernel (H.obj X) (H.mapEndRingHom Y e) :=
  LinearEquiv.ofBijective (targetCokernelMap H X e)
    ⟨targetCokernelMap_injective H e, targetCokernelMap_surjective H e⟩

/-- **The native Hom-operator cokernel is an actual integer-module object.**
The object is \(C_{X,e}=\operatorname{Hom}(X,Y)/\operatorname{range}P_e\),
retaining the actual Hom carrier universe.

Source: derived here. -/
def cokernelObject (X : E) (e : End Y) : ModuleCat.{vE} ℤ := ModuleCat.of ℤ (Cokernel X e)

/-- **Actual Hom-cokernel object zero is precisely operator surjectivity.**
One has \(\operatorname{IsZero}(C_{X,e})\iff P_e\) is surjective.

**Context.** The native module identity detects zero of every quotient
class, and native quotient zero means membership in the actual operator range.
No expected zero-object factory or surjectivity outcome is supplied.

Source: derived here. -/
theorem cokernelObject_isZero_iff (e : End Y) :
    IsZero (cokernelObject X e) ↔ Function.Surjective (postOperator X e) := by
  constructor
  · intro h f
    have hid : 𝟙 (cokernelObject X e) = (0 : cokernelObject X e ⟶ cokernelObject X e) :=
      h.eq_of_src _ _
    have hq := congrArg (fun a : cokernelObject X e ⟶ cokernelObject X e =>
      a (Submodule.Quotient.mk f)) hid
    change (Submodule.Quotient.mk f : Cokernel X e) = 0 at hq
    exact Submodule.Quotient.mk_eq_zero.mp hq
  · intro h
    apply (IsZero.iff_id_eq_zero (cokernelObject X e)).mpr
    ext q
    obtain ⟨f, rfl⟩ := (postOperator X e).range.mkQ_surjective q
    change (Submodule.Quotient.mk f : Cokernel X e) = 0
    exact Submodule.Quotient.mk_eq_zero.mpr (h f)

end MathlibExt.EndHom
