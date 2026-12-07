/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSparseCRTComponents

/-! # Enlarging the selected edges of a sparse CRT family -/

public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

/-- Forgetting added edge equations in a sparse native tuple family corresponds to
precomposition by the quotient map on each prime-power support. This is an equality
of coherent component data: restriction between exponents uses the same divisor
cast, and both routes through the component quotients preserve each representative. -/
theorem crtSparseTupleComponentsEquiv_forgetEdges {I : Type} (M : I → ℕ)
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
    ∀ x : FiniteCRTSparseTupleFamily M F k r T,
      let qmap (q : ℕ) : CRTSupportComponents M E q → CRTSupportComponents M F q :=
        Quot.lift (fun i : {i : I // q ∣ M i} ↦ Quot.mk _ i)
          (fun i j (h : E i.val j.val) ↦ Quot.sound (hEF i.val j.val h))
      let y := crtSparseTupleComponentsEquiv M F rings casts k r T hM x
      let pull : CRTSupportTupleData M E rings casts k r T :=
        { value := fun p e c ↦ y.value p e (qmap (p.val ^ e) c)
          reduce := fun p a b h i hi ↦ y.reduce p a b h i hi }
      crtSparseTupleComponentsEquiv M E rings casts k r T hM
        ⟨x.val, fun i j h ↦ x.property i j (hEF i j h)⟩ = pull := by
  intro x qmap y pull
  apply data_ext
  funext p e c
  induction c using Quot.ind with
  | mk i => rfl

end CategoryTheory.higherInfinitesimalsTuple
