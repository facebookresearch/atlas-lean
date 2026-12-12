/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/LinearAlgebra/Determinant.lean` (Mathlib):
Copyright (c) 2019 Johannes Hölzl. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Johannes Hölzl, Patrick Massot, Casper Putz, Anne Baanen
-/

module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.JordanHolder
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The characteristic polynomial along a composition series

* `LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`: for an endomorphism `f` of a finite
  free module `V` and an `f`-invariant submodule `W` with `W` and `V ⧸ W` finite free, the
  characteristic polynomial of `f` is the product of those of `f` on `W` and on `V ⧸ W`;
* `Module.End.charpoly_eq_prod_compositionSeries`: for an algebra `A` over a field `K`, an
  `A`-module `M` of finite dimension over `K` with a composition series and `a ∈ A`, the
  characteristic polynomial of `a` on `M` is the product of its characteristic polynomials on the
  composition factors.

The first statement is the characteristic-polynomial analogue of Mathlib's
`LinearMap.det_eq_det_mul_det`, from the same block-triangular matrix.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, proof of Theorem 2.4.6, p. 36.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial

section restrictMapQ

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]
  [Module.Finite R V] (W : Submodule R V) [Module.Free R W] [Module.Finite R W]
  [Module.Free R (V ⧸ W)] [Module.Finite R (V ⧸ W)]

open Module.Basis in
/-- **The characteristic polynomial of an endomorphism with an invariant submodule.** Let `f` be an
endomorphism of a finite free module `V` over a commutative ring and `W` an `f`-invariant
submodule such that `W` and `V ⧸ W` are finite free. Then the characteristic polynomial of `f` is
the product of the characteristic polynomials of `f` restricted to `W` and of the map `f` induces
on `V ⧸ W`: in a basis of `V` extending one of `W`, the matrix of `f` is block upper triangular. -/
theorem LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (f : V →ₗ[R] V)
    (hf : W ≤ W.comap f) :
    f.charpoly = (f.restrict hf).charpoly * (W.mapQ W f hf).charpoly := by
  classical
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Module.Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Module.Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (f.restrict hf)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (f ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W f hf)
  suffices LinearMap.toMatrix b b f = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix f b, this, ← LinearMap.charpoly_toMatrix _ bW,
      ← LinearMap.charpoly_toMatrix _ bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (f (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact hf (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

end restrictMapQ

namespace Module.End

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- For an algebra `A` over a field `K` and an `A`-module `M` that is finite over `K` through a
scalar tower `K → A → M`, every `A`-submodule of `M` is finite over `K`. -/
instance _root_.Submodule.finite_of_isScalarTower {M : Type*} [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [Module.Finite K M] (Q : Submodule A M) :
    Module.Finite K Q :=
  Module.Finite.of_injective (Q.subtype.restrictScalars K) Subtype.val_injective

/- An endomorphism of a zero-dimensional space has characteristic polynomial `1`. -/
private theorem charpoly_eq_one_of_finrank_eq_zero {X : Type*} [AddCommGroup X] [Module K X]
    [Module.Finite K X] (f : X →ₗ[K] X) (h : Module.finrank K X = 0) : f.charpoly = 1 :=
  Polynomial.eq_one_of_monic_natDegree_zero f.charpoly_monic (by rw [f.charpoly_natDegree, h])

/-- **Isomorphic modules give the same characteristic polynomials.** Let `A` be an algebra over a
field `K` and `X`, `Y` two `A`-modules of finite dimension over `K` through their `A`-actions. An
`A`-linear isomorphism `X ≃ Y` gives every `a ∈ A` the same characteristic polynomial on `X` and on
`Y`. -/
theorem charpoly_eq_of_linearEquiv {X Y : Type*} [AddCommGroup X] [Module A X] [Module K X]
    [IsScalarTower K A X] [Module.Finite K X] [AddCommGroup Y] [Module A Y] [Module K Y]
    [IsScalarTower K A Y] [Module.Finite K Y] (e : X ≃ₗ[A] Y) (a : A) :
    (DistribSMul.toLinearMap K X a).charpoly =
      (DistribSMul.toLinearMap K Y a).charpoly := by
  rw [← LinearEquiv.charpoly_conj (e.restrictScalars K)]
  congr 1
  ext y
  simp [LinearEquiv.conj_apply]

/- The product formula for an `A`-submodule. -/
private theorem charpoly_eq_mul_quotient {X : Type*} [AddCommGroup X] [Module A X] [Module K X]
    [IsScalarTower K A X] [Module.Finite K X] (W : Submodule A X) (a : A) :
    (DistribSMul.toLinearMap K X a).charpoly =
      (DistribSMul.toLinearMap K W a).charpoly *
        (DistribSMul.toLinearMap K (X ⧸ W) a).charpoly := by
  have hf : W.restrictScalars K ≤ (W.restrictScalars K).comap
      (DistribSMul.toLinearMap K X a) := fun x hx => W.smul_mem a hx
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (W.restrictScalars K) _ hf]
  congr 2

/- The product formula for three nested submodules. -/
private theorem charpoly_factor_trans {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [Module.Finite K M] {P Q R : Submodule A M} (hPQ : P ≤ Q) (hQR : Q ≤ R)
    (a : A) :
    (DistribSMul.toLinearMap K (↥R ⧸ Submodule.comap (Submodule.subtype R) P) a).charpoly =
      (DistribSMul.toLinearMap K (↥Q ⧸ Submodule.comap (Submodule.subtype Q) P) a).charpoly *
        (DistribSMul.toLinearMap K (↥R ⧸ Submodule.comap (Submodule.subtype R) Q) a).charpoly := by
  set S := P.comap R.subtype
  set T := Q.comap R.subtype
  have hST : S ≤ T := Submodule.comap_mono hPQ
  rw [charpoly_eq_mul_quotient (T.map S.mkQ) a,
    charpoly_eq_of_linearEquiv (Submodule.quotientQuotientEquivQuotient S T hST) a]
  congr 1
  -- the image of `T` in `R / S` is `Q / P`
  let g : ↥Q →ₗ[A] ↥R ⧸ S := S.mkQ ∘ₗ Submodule.inclusion hQR
  have hker : LinearMap.ker g = P.comap Q.subtype := by
    ext x
    simp [g, S, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  have hrange : LinearMap.range g = T.map S.mkQ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Submodule.inclusion hQR x, by simp [T], rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have e : (↥Q ⧸ Submodule.comap (Submodule.subtype Q) P) ≃ₗ[A] ↥(T.map S.mkQ) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (g.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
  exact (charpoly_eq_of_linearEquiv e a).symm

/-- **The characteristic polynomial on a module is the product over its composition factors.** Let
`A` be an algebra over a field `K` and `M` an `A`-module of finite dimension over `K`, with a
composition series `0 = M₀ ⊂ M₁ ⊂ ⋯ ⊂ M_r = M` of `A`-submodules. Then for every `a ∈ A`, the
characteristic polynomial of `a` acting on `M` is the product of its characteristic polynomials on
the composition factors `M_{i+1} / M_i`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, proof of Theorem 2.4.6, p. 36. -/
theorem charpoly_eq_prod_compositionSeries {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [Module.Finite K M] (s : CompositionSeries (Submodule A M))
    (hs₀ : s.head = ⊥) (hs : s.last = ⊤) (a : A) :
    (DistribSMul.toLinearMap K M a).charpoly =
      ∏ i : Fin s.length,
        (DistribSMul.toLinearMap K (↥(s i.succ) ⧸
          Submodule.comap (Submodule.subtype (s i.succ)) (s i.castSucc)) a).charpoly := by
  -- the product along any monotone chain
  suffices h : ∀ (n : ℕ) (N : Fin (n + 1) → Submodule A M), Monotone N →
      (DistribSMul.toLinearMap K (↥(N (Fin.last n)) ⧸ Submodule.comap
        (Submodule.subtype (N (Fin.last n))) (N 0)) a).charpoly =
        ∏ i : Fin n, (DistribSMul.toLinearMap K (↥(N i.succ) ⧸
          Submodule.comap (Submodule.subtype (N i.succ)) (N i.castSucc)) a).charpoly by
    rw [← h s.length s.toFun s.strictMono.monotone]
    have h0 : s.toFun 0 = ⊥ := hs₀
    have hl : s.toFun (Fin.last s.length) = ⊤ := hs
    have e : M ≃ₗ[A] (↥(s.toFun (Fin.last s.length)) ⧸ Submodule.comap
        (Submodule.subtype (s.toFun (Fin.last s.length))) (s.toFun 0)) :=
      (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hl.symm)).trans
        (Submodule.quotEquivOfEqBot _ (by simp [h0])).symm
    exact charpoly_eq_of_linearEquiv e a
  intro n
  induction n with
  | zero =>
    intro N _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    refine charpoly_eq_one_of_finrank_eq_zero _ ?_
    have : Subsingleton (↥(N (Fin.last 0)) ⧸ Submodule.comap
        (Submodule.subtype (N (Fin.last 0))) (N 0)) := by
      rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
      rfl
    exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    intro N hN
    rw [Fin.prod_univ_castSucc]
    have hle : N 0 ≤ N (Fin.last n).castSucc := hN (Fin.zero_le _)
    have hle' : N (Fin.last n).castSucc ≤ N (Fin.last (n + 1)) := hN (Fin.le_last _)
    rw [charpoly_factor_trans hle hle' a]
    have := ih (fun i => N i.castSucc) (hN.comp Fin.strictMono_castSucc.monotone)
    simp only [Fin.castSucc_zero] at this
    rw [this]
    rfl

end Module.End
