/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleMapMono
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.TensorProduct.Pi

/-!
The second projection of two copies of a field is monic on cubic tuples. Tensoring that
very projection with the dual numbers loses monicity: a pure tensor supported on the
first factor supplies a nonzero square-zero coordinate in the kernel.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj TensorProduct

namespace HigherTupleMapMonoScalarExtensionTests

open HigherTupleMapMonoTests (asInternal)
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev k := ZMod 5
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev B := DualNumber k
private abbrev P := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := higherInfinitesimalsTuple A 2 2
private abbrev p : k × k →ₐ[k] k := AlgHom.snd k k k
private abbrev original := asInternal p.toRingHom

private theorem first_zero {T : Type} (x : T ⟶ D (k × k)) (i : Fin 2) (t : T) :
    ((x ≫ coord (k × k) 2 2 i) t).1 = 0 := by
  let a := x ≫ coord (k × k) 2 2 i
  have h := prod_coord (k × k) 2 2 x (fun _ ↦ i)
  rw [Fin.prod_univ_three] at h
  have h₃ : (a t).1 * (a t).1 * (a t).1 = 0 :=
    congrArg (fun q : T ⟶ k × k ↦ (q t).1) h
  exact eq_zero_of_pow_eq_zero (by simpa only [pow_succ, pow_zero, one_mul] using h₃ :
    (a t).1 ^ (3 : ℕ) = 0)

example : Mono (map 2 2 original) := by
  constructor
  intro T x y h
  apply higherInfinitesimalsTuple.hom_ext (k × k) 2 2
  intro i
  apply ConcreteCategory.ext_apply
  intro t
  apply Prod.ext
  · exact (first_zero x i t).trans (first_zero y i t).symm
  · have he := congrArg (fun a : T ⟶ D k ↦ a ≫ coord k 2 2 i) h
    rw [Category.assoc, Category.assoc, map_coord, ← Category.assoc,
      ← Category.assoc] at he
    exact ConcreteCategory.congr_hom he t

private abbrev A' := B ⊗[k] (k × k)
private abbrev B' := B ⊗[k] k
private abbrev extension : A' →ₐ[B] B' := Algebra.TensorProduct.map (AlgHom.id B B) p
private abbrev extended := asInternal (A := A') (B := B') extension.toRingHom
private abbrev productComparison := Algebra.TensorProduct.prodRight k B B k k
private abbrev rightUnit := Algebra.TensorProduct.rid k B B

/-- The native tensor product comparison identifies the extended projection on every tensor. -/
example (a : A') : extension a = (productComparison a).2 := by
  induction a using TensorProduct.inductionOn with
  | tmul a b => rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.prodRight_tmul]; rfl
  | add a b ha hb => rw [map_add, map_add, ha, hb]; rfl

private abbrev ε : B := TrivSqZeroExt.inr 1
private def scalarPair (keep : Bool) (i : Fin 2) : k × k :=
  (if keep && i == 0 then 1 else 0, 1)
private def entries (keep : Bool) (i : Fin 2) : P ⟶ A' :=
  ↾fun _ ↦ ε ⊗ₜ[k] scalarPair keep i

private abbrev readProduct : A' ≃ₐ[B] B × B :=
  productComparison.trans (AlgEquiv.prodCongr rightUnit rightUnit)

private theorem readProduct_tmul (a : k × k) :
    readProduct (ε ⊗ₜ[k] a) = (a.1 • ε, a.2 • ε) := by
  change (rightUnit (productComparison (ε ⊗ₜ[k] a)).1,
    rightUnit (productComparison (ε ⊗ₜ[k] a)).2) = _
  rw [Algebra.TensorProduct.prodRight_tmul]
  rfl

private theorem words (keep : Bool) (w : Fin 3 → Fin 2) : (∏ j, entries keep (w j)) = 0 := by
  rw [Fin.prod_univ_three]
  apply ConcreteCategory.ext_apply
  intro t
  change (ε ⊗ₜ[k] scalarPair keep (w 0)) * (ε ⊗ₜ[k] scalarPair keep (w 1)) *
    (ε ⊗ₜ[k] scalarPair keep (w 2)) = 0
  apply readProduct.injective
  simp only [map_mul, readProduct_tmul, map_zero]
  have product (s t : k) : (s • ε) * (t • ε) = 0 := by
    change (s • (TrivSqZeroExt.inr (1 : k) : B)) * (t • (TrivSqZeroExt.inr (1 : k) : B)) = 0
    rw [← TrivSqZeroExt.inr_smul, ← TrivSqZeroExt.inr_smul]
    exact TrivSqZeroExt.inr_mul_inr k _ _
  apply Prod.ext
  · change ((scalarPair keep (w 0)).1 • ε) * ((scalarPair keep (w 1)).1 • ε) * _ = 0
    rw [product, zero_mul]
  · change ((scalarPair keep (w 0)).2 • ε) * ((scalarPair keep (w 1)).2 • ε) * _ = 0
    rw [product, zero_mul]

private def point (keep : Bool) : P ⟶ D A' := lift A' 2 2 (entries keep) (words keep)

private theorem coord_read (keep : Bool) (i : Fin 2) :
    (point keep ≫ coord A' 2 2 i) PUnit.unit = ε ⊗ₜ[k] scalarPair keep i :=
  ConcreteCategory.congr_hom (lift_coord A' 2 2 (entries keep) (words keep) i) PUnit.unit

private theorem first_read (keep : Bool) :
    rightUnit (productComparison ((point keep ≫ coord A' 2 2 0) PUnit.unit)).1 =
      if keep then ε else 0 := by
  rw [coord_read, Algebra.TensorProduct.prodRight_tmul]
  cases keep <;> simp [scalarPair, Algebra.TensorProduct.rid_tmul]

private theorem image_coord (keep : Bool) (i : Fin 2) :
    (point keep ≫ map 2 2 extended) ≫ coord B' 2 2 i = (↾fun _ ↦ ε ⊗ₜ[k] (1 : k)) := by
  rw [Category.assoc, map_coord, ← Category.assoc, point, lift_coord]
  apply ConcreteCategory.ext_apply
  intro t
  change extension (ε ⊗ₜ[k] scalarPair keep i) = _
  rw [Algebra.TensorProduct.map_tmul]
  rfl

example : rightUnit (((point true ≫ map 2 2 extended) ≫ coord B' 2 2 0) PUnit.unit) = ε := by
  rw [image_coord]
  change rightUnit (ε ⊗ₜ[k] (1 : k)) = ε
  rw [Algebra.TensorProduct.rid_tmul, one_smul]

example : ¬ Mono (map 2 2 extended) := by
  intro h
  let _ : Mono (map 2 2 extended) := h
  have same : point true ≫ map 2 2 extended = point false ≫ map 2 2 extended := by
    apply higherInfinitesimalsTuple.hom_ext B' 2 2
    intro i
    exact (image_coord true i).trans (image_coord false i).symm
  have he := congrArg (fun q : P ⟶ D A' ↦
    rightUnit (productComparison ((q ≫ coord A' 2 2 0) PUnit.unit)).1)
    ((cancel_mono (map 2 2 extended)).mp same)
  rw [first_read, first_read] at he
  have hε : ε = 0 := he
  exact (by decide : (1 : k) ≠ 0) (congrArg TrivSqZeroExt.snd hε)

end HigherTupleMapMonoScalarExtensionTests
