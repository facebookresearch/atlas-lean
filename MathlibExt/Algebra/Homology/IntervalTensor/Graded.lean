/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntervalTensor.Differential
import Mathlib.Tactic

/-!
# Graded maps out of the interval tensor
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex MonoidalCategory
open scoped TensorProduct
namespace ChainComplex.IntervalTensor
universe u
variable {R : Type u} [CommRing R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
variable {A : ModuleCat.{u} R} {n : ℕ}

private abbrev pairLeg {M : ModuleCat.{u} R} (a b : M ⟶ A) :
    ((interval R).X 0 ⊗ M) ⟶ A := ModuleCat.ofHom <| TensorProduct.lift <|
  (LinearMap.toSpanSingleton R _ a.hom).coprod (LinearMap.toSpanSingleton R _ b.hom)

private abbrev lineLeg {M : ModuleCat.{u} R} (s : M ⟶ A) :
    ((interval R).X 1 ⊗ M) ⟶ A := (λ_ M).hom ≫ s

private def leg (a b : C.X n ⟶ A) (s : ∀ j, j + 1 = n → (C.X j ⟶ A)) :
    ∀ i j, i + j = n → (((interval R).X i ⊗ C.X j) ⟶ A)
  | 0, j, hj => eqToHom (by rw [Nat.zero_add] at hj; subst n; rfl) ≫ pairLeg a b
  | 1, j, hj => lineLeg (s j (by omega))
  | _ + 2, _, _ => 0

/-- **A graded map out of the interval tensor is determined on vertices and edges.**
In degree $n$, prescribe two linear maps from $C_n$ and, when $n=j + 1$, a linear map from
$C_j$. They extend to the degree-$n$ term of $I\otimes C$. No shifted copy occurs at $n=0$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, for the integral chain-map correspondence. The degreewise
extension over a commutative ring is derived here. -/
@[no_expose] def degreeMap (a b : C.X n ⟶ A) (s : ∀ j, j + 1 = n → (C.X j ⟶ A)) :
    (tensor R C).X n ⟶ A :=
  mapBifunctorDesc (K₁ := interval R) (K₂ := C) (F := curriedTensor _) (c := .down ℕ) (leg C a b s)

lemma vertex_degreeMap (a b : C.X n ⟶ A) (s : ∀ j, j + 1 = n → (C.X j ⟶ A)) (v : Bool) :
    vertex C v n ≫ degreeMap C a b s = if v then b else a := by
  rw [vertex, degreeMap, Category.assoc, ι_mapBifunctorDesc]; cases v <;> ext x <;>
    simp [leg, pairLeg, point, LinearMap.coprod_apply, TensorProduct.lift.tmul,
      LinearMap.toSpanSingleton_apply]

lemma edge_degreeMap (j : ℕ) (a b : C.X (j + 1) ⟶ A)
    (s : ∀ k, k + 1 = j + 1 → (C.X k ⟶ A)) : edge C j ≫ degreeMap C a b s = s j rfl := by
  rw [edge, degreeMap, Category.assoc, ι_mapBifunctorDesc]; ext x
  change (s j rfl) ((1 : R) • x) = _; rw [one_smul]

lemma degree_ext {g h : (tensor R C).X n ⟶ A}
    (hv : ∀ v, vertex C v n ≫ g = vertex C v n ≫ h)
    (he : ∀ j (e : j + 1 = n), edge C j ≫ eqToHom (congrArg (tensor R C).X e) ≫ g =
      edge C j ≫ eqToHom (congrArg (tensor R C).X e) ≫ h) : g = h := by
  apply mapBifunctor.hom_ext (K₁ := interval R) (K₂ := C) (F := curriedTensor _) (c := .down ℕ)
  intro i j hij; change i + j = n at hij
  apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro v x
  cases i with
  | zero =>
    have e : j = n := by omega
    subst e
    obtain ⟨r, t⟩ := v
    have h₀ := ConcreteCategory.congr_hom (hv false) x
    have h₁ := ConcreteCategory.congr_hom (hv true) x
    have eq : ((r, t) : R × R) = r • point R false + t • point R true := by
      ext <;> simp [point]
    change g (ιTensorObj (interval R) C 0 j j _ ((r, t) ⊗ₜ[R] x)) =
      h (ιTensorObj (interval R) C 0 j j _ ((r, t) ⊗ₜ[R] x))
    rw [eq, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
    simp only [map_add, map_smul]
    exact congrArg₂ (· + ·) (congrArg (r • ·) h₀) (congrArg (t • ·) h₁)
  | succ i => cases i with
    | zero =>
      have e : j + 1 = n := by omega
      subst e
      have H := he j rfl; simp only [eqToHom_refl, Category.id_comp] at H
      change g (ιTensorObj (interval R) C 1 j (j + 1) _ (v ⊗ₜ[R] x)) =
        h (ιTensorObj (interval R) C 1 j (j + 1) _ (v ⊗ₜ[R] x))
      calc
        _ = g (edge C j (v • x)) := by rw [edge_apply, ← TensorProduct.smul_tmul]; simp
        _ = h (edge C j (v • x)) := ConcreteCategory.congr_hom H _
        _ = _ := by rw [edge_apply, ← TensorProduct.smul_tmul]; simp
    | succ i =>
      have z : v = 0 := Subsingleton.elim _ _
      rw [z, TensorProduct.zero_tmul]; simp

end ChainComplex.IntervalTensor
