/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Ideal.Operations

/-!
# Nilpotent augmentations of dual-number algebras

For a commutative `R`-algebra `W`, an augmentation of `W` extends to `W[ε]` by
first taking the ordinary coefficient. If the augmentation ideal of `W` has
vanishing `n`th power, that of `W[ε]` has vanishing `(n+1)`st power. A basis of `W`
gives a basis of `W[ε]` indexed by two copies of its index type.
-/

public section

noncomputable section

namespace DualNumber

variable {R W ι : Type*} [CommRing R] [CommRing W] [Algebra R W]

/-- The augmentation on `W[ε]` that discards the infinitesimal coefficient before applying
`α : W →ₐ[R] R`. -/
def augmentationAlong (α : W →ₐ[R] R) : DualNumber W →ₐ[R] R :=
  α.comp (TrivSqZeroExt.fstHom R W W)

@[simp]
theorem augmentationAlong_apply (α : W →ₐ[R] R) (z : DualNumber W) :
    augmentationAlong α z = α z.fst := by rfl

/-- If the `n`th power of the augmentation ideal of `W` vanishes, the `(n+1)`st power
of the augmentation ideal of `W[ε]` vanishes. -/
theorem ker_augmentationAlong_pow_succ (α : W →ₐ[R] R) (n : ℕ)
    (h : RingHom.ker α.toRingHom ^ n = ⊥) :
    RingHom.ker (augmentationAlong α).toRingHom ^ (n + 1) = ⊥ := by
  let inl := (TrivSqZeroExt.inlAlgHom R W W).toRingHom
  let I : Ideal (DualNumber W) := (RingHom.ker α.toRingHom).map inl
  let J : Ideal (DualNumber W) := TrivSqZeroExt.kerIdeal W W
  have hinl : RingHom.ker (augmentationAlong α).toRingHom ≤ I ⊔ J := by
    intro z hz
    have hz' : z.fst ∈ RingHom.ker α.toRingHom := hz
    have hfst : TrivSqZeroExt.inl z.fst ∈ I := Ideal.mem_map_of_mem inl hz'
    have hsnd : TrivSqZeroExt.inr z.snd ∈ J :=
      (TrivSqZeroExt.mem_kerIdeal_iff_inr W W _).mpr (by rw [TrivSqZeroExt.snd_inr])
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z]
    have hl : I ≤ I ⊔ J := le_sup_left
    have hr : J ≤ I ⊔ J := le_sup_right
    exact (I ⊔ J).add_mem (hl hfst) (hr hsnd)
  have hI : I ^ n = ⊥ := by
    rw [show I = (RingHom.ker α.toRingHom).map inl by rfl, ← Ideal.map_pow, h, Ideal.map_bot]
  have hJ : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq W W
  apply le_bot_iff.mp
  refine (Ideal.pow_right_mono hinl _).trans ?_
  rw [← Ideal.add_eq_sup, add_pow I J (n + 1), Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro i hi
  by_cases hn : n ≤ i
  · have hzero : I ^ i = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right hn).trans hI.le)
    simp [hzero]
  · have hp : 2 ≤ n + 1 - i := by omega
    have hzero : J ^ (n + 1 - i) = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right hp).trans hJ.le)
    simp [hzero]

private def ofPair : (W × W) ≃ₗ[R] DualNumber W where
  toFun p := (p : TrivSqZeroExt W W)
  invFun z := (z.fst, z.snd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A basis of `W[ε]` with two copies of a basis of `W`: ordinary and infinitesimal. -/
def basisAlong (basis : Module.Basis ι R W) : Module.Basis (ι ⊕ ι) R (DualNumber W) :=
  (basis.prod basis).map ofPair

@[simp]
theorem basisAlong_inl (basis : Module.Basis ι R W) (i : ι) :
    basisAlong basis (Sum.inl i) = TrivSqZeroExt.inl (basis i) := by
  simp [basisAlong]
  rfl

/-- The infinitesimal basis vector is the corresponding coefficient times `eps`. -/
@[simp]
theorem basisAlong_inr (basis : Module.Basis ι R W) (i : ι) :
    basisAlong basis (Sum.inr i) = basis i • (eps : DualNumber W) := by
  rw [← inr_eq_smul_eps]
  simp [basisAlong, -inr_eq_smul_eps]
  rfl

/-- The ordinary coordinates in the dual-number basis are the coordinates of `z.fst`. -/
@[simp]
theorem basisAlong_repr_inl (basis : Module.Basis ι R W) (z : DualNumber W) (i : ι) :
    (basisAlong basis).repr z (Sum.inl i) = basis.repr z.fst i := by
  change (basis.prod basis).repr (z.fst, z.snd) (Sum.inl i) = _
  exact basis.prod_repr_inl basis _ i

/-- The infinitesimal coordinates in the dual-number basis are the coordinates of `z.snd`. -/
@[simp]
theorem basisAlong_repr_inr (basis : Module.Basis ι R W) (z : DualNumber W) (i : ι) :
    (basisAlong basis).repr z (Sum.inr i) = basis.repr z.snd i := by
  change (basis.prod basis).repr (z.fst, z.snd) (Sum.inr i) = _
  exact basis.prod_repr_inr basis _ i

end DualNumber
