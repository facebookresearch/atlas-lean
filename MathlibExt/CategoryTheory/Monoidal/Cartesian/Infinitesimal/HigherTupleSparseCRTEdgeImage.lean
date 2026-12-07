/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTEdgeEnlargement
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents

/-! # The image of forgetting sparse CRT edge equations -/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

/-- Coherent component data come from a family with the larger edge set exactly when the
values at each prime power are constant on the fibers of its component quotient map.
Descent retains all inter-exponent reductions, and the original sparse CRT inverse
then gives the vertex tuples with the larger edge set. -/
theorem crtSparseTupleComponents_forgetEdges_image_iff {I : Type} (M : I → ℕ)
    {E F : I → I → Prop} (hEF : ∀ i j, E i j → F i j)
    (rings : ∀ m : ℕ, CommRingObj (C := Type) (ZMod m))
    (casts : letI := rings;
      ∀ (a b : ℕ) (h : b ∣ a), IsRingHom (↾(ZMod.castHom h (ZMod b)) : ZMod a ⟶ ZMod b))
    (k r : ℕ) (T : Type) (hM : ∀ i, M i ≠ 0) :
    letI := rings
    letI : ∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_left (M i) (M j)) _) :
        ZMod (M i) ⟶ ZMod (Nat.gcd (M i) (M j))) := fun _ _ ↦ casts _ _ _
    letI : ∀ i j, IsRingHom (↾(ZMod.castHom (Nat.gcd_dvd_right (M i) (M j)) _) :
        ZMod (M j) ⟶ ZMod (Nat.gcd (M i) (M j))) := fun _ _ ↦ casts _ _ _
    ∀ x : CRTSupportTupleData M E rings casts k r T,
      let qmap (q : ℕ) : CRTSupportComponents M E q → CRTSupportComponents M F q :=
        Quot.lift (fun i : {i : I // q ∣ M i} ↦ Quot.mk _ i)
          (fun i j (h : E i.val j.val) ↦ Quot.sound (hEF i.val j.val h))
      (∃ z : FiniteCRTSparseTupleFamily M F k r T,
        crtSparseTupleComponentsEquiv M E rings casts k r T hM
          ⟨z.val, fun i j h ↦ z.property i j (hEF i j h)⟩ = x) ↔
      ∀ (p : {p : ℕ // p.Prime}) (e : ℕ) (a b : CRTSupportComponents M E (p.val ^ e)),
        qmap (p.val ^ e) a = qmap (p.val ^ e) b → x.value p e a = x.value p e b := by
  classical
  intro x qmap
  constructor
  · rintro ⟨z, rfl⟩ p e a b hab
    rw [crtSparseTupleComponentsEquiv_forgetEdges M hEF rings casts k r T hM z]
    exact congrArg ((crtSparseTupleComponentsEquiv M F rings casts k r T hM z).value p e) hab
  · intro hf
    have surj (q : ℕ) : Function.Surjective (qmap q) := by
      intro a
      induction a using Quot.ind with
      | mk i => exact ⟨Quot.mk _ i, rfl⟩
    choose sectionOf hsection using surj
    let y : CRTSupportTupleData M F rings casts k r T :=
      { value := fun p e c ↦ x.value p e (sectionOf (p.val ^ e) c)
        reduce := fun p a b h i hi ↦ by
          let vb : CRTSupportComponents M E (p.val ^ b) := Quot.mk _ ⟨i, hi⟩
          let va : CRTSupportComponents M E (p.val ^ a) :=
            Quot.mk _ ⟨i, (pow_dvd_pow p.val h).trans hi⟩
          have hb := hf p b _ vb (hsection _ (qmap _ vb))
          have ha := hf p a _ va (hsection _ (qmap _ va))
          change x.value p b (sectionOf _ (qmap _ vb)) ≫ _ =
            x.value p a (sectionOf _ (qmap _ va))
          rw [hb, ha]
          exact x.reduce p a b h i hi }
    let eqF := crtSparseTupleComponentsEquiv M F rings casts k r T hM
    let z := eqF.symm y
    refine ⟨z, (crtSparseTupleComponentsEquiv_forgetEdges M hEF rings casts k r T hM z).trans ?_⟩
    apply data_ext
    funext p e c
    change (eqF z).value p e (qmap _ c) = x.value p e c
    rw [show eqF z = y from eqF.apply_symm_apply y]
    exact hf p e _ c (hsection _ (qmap _ c))

end CategoryTheory.higherInfinitesimalsTuple
