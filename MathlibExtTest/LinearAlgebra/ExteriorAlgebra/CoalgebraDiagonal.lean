/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.ExteriorAlgebra.CoalgebraDiagonal
import MathlibExt.LinearAlgebra.ExteriorPower.Unshuffle
import MathlibExt.LinearAlgebra.ExteriorPower.Projection
import MathlibExt.LinearAlgebra.ExteriorPower.FixedSlot
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Integral Koszul interchange and signed unshuffle

Two distinct integral coordinate vectors detect the negative (1,1)
interchange coefficient. Their product has the four-term exterior coproduct.
The degree-(1,1) unshuffle is computed through the native quotient of block
permutations, whose block subgroup is trivial here. The zero-degree unshuffle
retains both unit wedges. Fixed-slot relations are checked in degrees zero
and one, and the actual degree-two diagonal is reconstructed on those same
independent generators. In characteristic two the interchange is the ordinary swap.
-/

noncomputable section
open scoped TensorProduct BigOperators
namespace IntegralExteriorCoalgebraTests
private abbrev V := Fin 2 → ℤ
private abbrev E := ExteriorAlgebra ℤ V
private def e (i : Fin 2) : V := Pi.single i 1
private abbrev a : ⋀[ℤ]^1 V := exteriorPower.ιMulti ℤ 1 (fun _ => e 0)
private abbrev b : ⋀[ℤ]^1 V := exteriorPower.ιMulti ℤ 1 (fun _ => e 1)
private def coordinate (i : Fin 2) : E →ₗ[ℤ] ℤ :=
  (LinearMap.proj i : V →ₗ[ℤ] ℤ).comp
    ((exteriorPower.oneEquiv ℤ V).toLinearMap.comp (exteriorPower.projection ℤ V 1))
private def read (i j : Fin 2) : E ⊗[ℤ] E →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (coordinate i) (coordinate j))
private lemma coordinate_ιMulti (i j : Fin 2) :
    coordinate i ((exteriorPower.ιMulti ℤ 1 (fun _ => e j) : ⋀[ℤ]^1 V) : E) = (e j) i := by
  change ((exteriorPower.oneEquiv ℤ V)
    (exteriorPower.projection ℤ V 1
      ((exteriorPower.ιMulti ℤ 1 (fun _ => e j) : ⋀[ℤ]^1 V) : E))) i = (e j) i
  rw [exteriorPower.projection_subtype_apply, exteriorPower.oneEquiv_ιMulti]
private lemma read_tmul (i j : Fin 2) (x y : E) :
    read i j (x ⊗ₜ[ℤ] y) = coordinate i x • coordinate j y := by
  change (TensorProduct.lid ℤ ℤ)
    ((TensorProduct.map (coordinate i) (coordinate j)) (x ⊗ₜ[ℤ] y)) =
      coordinate i x • coordinate j y
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
example :
    ExteriorAlgebra.koszulSwap ℤ V ((a : E) ⊗ₜ[ℤ] (b : E)) =
      -((b : E) ⊗ₜ[ℤ] (a : E)) ∧
    read 1 0 (ExteriorAlgebra.koszulSwap ℤ V ((a : E) ⊗ₜ[ℤ] (b : E))) = -1 := by
  constructor
  · simpa only [Nat.mul_one, pow_one, neg_one_smul] using
      ExteriorAlgebra.koszulSwap_tmul ℤ V 1 1 a b
  · have hb : coordinate 1 (b : E) = (1 : ℤ) := by
      simpa only [b, e, Pi.single_eq_same] using coordinate_ιMulti (1 : Fin 2) (1 : Fin 2)
    have ha : coordinate 0 (a : E) = (1 : ℤ) := by
      simpa only [a, e, Pi.single_eq_same] using coordinate_ιMulti (0 : Fin 2) (0 : Fin 2)
    rw [ExteriorAlgebra.koszulSwap_tmul]
    simp only [Nat.mul_one, pow_one, neg_one_smul, map_neg, read_tmul, hb, ha, one_smul]
example :
    ExteriorAlgebra.coproduct ℤ V (ExteriorAlgebra.ι ℤ (e 0) * ExteriorAlgebra.ι ℤ (e 1)) =
      (ExteriorAlgebra.ι ℤ (e 0) * ExteriorAlgebra.ι ℤ (e 1)) ⊗ₜ[ℤ] (1 : E) +
      ExteriorAlgebra.ι ℤ (e 0) ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ (e 1) -
      ExteriorAlgebra.ι ℤ (e 1) ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ (e 0) +
      (1 : E) ⊗ₜ[ℤ] (ExteriorAlgebra.ι ℤ (e 0) * ExteriorAlgebra.ι ℤ (e 1)) := by
  rw [ExteriorAlgebra.coproduct_ι_mul, ExteriorAlgebra.coproduct_ι]
  simp only [map_add, ExteriorAlgebra.signedInsertion_tmul, one_mul, mul_one,
    map_one, CliffordAlgebra.involute_ι, TensorProduct.neg_tmul]
  abel

private abbrev S := Fin 1 ⊕ Fin 1
private abbrev G := Equiv.Perm S
private abbrev Q := Equiv.Perm.ModSumCongr (Fin 1) (Fin 1)
private lemma blockRange :
    (Equiv.Perm.sumCongrHom (Fin 1) (Fin 1)).range = ⊥ := by
  letI : Subsingleton (Equiv.Perm (Fin 1)) :=
    ⟨fun x y => Equiv.ext (fun i => (Fin.eq_zero _).trans (Fin.eq_zero _).symm)⟩
  ext σ
  change (∃ t, Equiv.Perm.sumCongrHom (Fin 1) (Fin 1) t = σ) ↔ σ = 1
  constructor
  · rintro ⟨t, rfl⟩
    have ht : t = 1 := Subsingleton.elim _ _
    rw [ht, map_one]
  · intro h
    exact ⟨1, (map_one _).trans h.symm⟩
private noncomputable abbrev cosets : G ≃ Q :=
  Equiv.ofBijective (fun σ => (Quotient.mk'' σ : Q)) (by
    constructor
    · intro σ τ h
      have hm : σ⁻¹ * τ ∈ (Equiv.Perm.sumCongrHom (Fin 1) (Fin 1)).range :=
        (QuotientGroup.eq).mp h
      rw [blockRange] at hm
      change σ⁻¹ * τ = 1 at hm
      exact inv_mul_eq_one.mp hm
    · intro q
      refine Quotient.inductionOn q ?_
      intro σ
      exact ⟨σ, rfl⟩)
private abbrev flip : G := Equiv.sumComm (Fin 1) (Fin 1)
private lemma flip_swap :
    flip = Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) := by
  apply Equiv.ext
  intro i
  cases i with
  | inl j => fin_cases j; rfl
  | inr j => fin_cases j; rfl
private abbrev l : S := Sum.inl 0
private abbrev r : S := Sum.inr 0
private lemma two_cases (x : S) : x = l ∨ x = r := by
  cases x with
  | inl i => left; congr 1; exact Fin.eq_zero i
  | inr i => right; congr 1; exact Fin.eq_zero i
private lemma permutation_cases (σ : G) : σ = 1 ∨ σ = flip := by
  rcases two_cases (σ l) with hl | hr
  · have hr' : σ r = r := by
      rcases two_cases (σ r) with hrl | hrr
      · have hbad : r = l := σ.injective (hrl.trans hl.symm)
        exact False.elim (by cases hbad)
      · exact hrr
    left
    apply Equiv.ext
    intro x
    rcases two_cases x with rfl | rfl
    · exact hl
    · exact hr'
  · have hl' : σ r = l := by
      rcases two_cases (σ r) with hrl | hrr
      · exact hrl
      · have hbad : r = l := σ.injective (hrr.trans hr.symm)
        exact False.elim (by cases hbad)
    right
    apply Equiv.ext
    intro x
    rcases two_cases x with rfl | rfl
    · exact hr
    · exact hl'
private lemma unshuffle_two :
    exteriorPower.unshuffle ℤ V 1 1 (exteriorPower.ιMulti ℤ 2 ![e 0, e 1]) =
      a ⊗ₜ[ℤ] b - b ⊗ₜ[ℤ] a := by
  have hu : (Finset.univ : Finset G) = {1, flip} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact permutation_cases σ
  have hn : (1 : G) ∉ ({flip} : Finset G) := by decide
  let F : Q → (⋀[ℤ]^1 V) ⊗[ℤ] (⋀[ℤ]^1 V) := fun q =>
    AlternatingMap.domCoprod.summand (exteriorPower.ιMulti ℤ 1)
      (exteriorPower.ιMulti ℤ 1) q
        ((![e 0, e 1] : Fin 2 → V) ∘ (finSumFinEquiv : S ≃ Fin 2))
  rw [exteriorPower.unshuffle_apply_ιMulti]
  change (∑ q : Q, F q) = _
  rw [(cosets.sum_comp F).symm, hu, Finset.sum_insert hn, Finset.sum_singleton]
  change F (Quotient.mk'' (1 : G)) + F (Quotient.mk'' flip) = _
  dsimp only [F]
  rw [exteriorPower.unshuffle_summand_representative,
    exteriorPower.unshuffle_summand_representative]
  have hl : (fun i : Fin 1 => (![e 0, e 1] : Fin 2 → V)
      (finSumFinEquiv ((1 : G) (Sum.inl i)))) = fun _ : Fin 1 => e 0 := by
    funext i; fin_cases i; rfl
  have hr : (fun i : Fin 1 => (![e 0, e 1] : Fin 2 → V)
      (finSumFinEquiv ((1 : G) (Sum.inr i)))) = fun _ : Fin 1 => e 1 := by
    funext i; fin_cases i; rfl
  have hfl : (fun i : Fin 1 => (![e 0, e 1] : Fin 2 → V)
      (finSumFinEquiv (flip (Sum.inl i)))) = fun _ : Fin 1 => e 1 := by
    funext i; fin_cases i; rfl
  have hfr : (fun i : Fin 1 => (![e 0, e 1] : Fin 2 → V)
      (finSumFinEquiv (flip (Sum.inr i)))) = fun _ : Fin 1 => e 0 := by
    funext i; fin_cases i; rfl
  rw [hl, hr, hfl, hfr]
  have hs : Equiv.Perm.sign flip = -1 := by simp [flip_swap]
  rw [Equiv.Perm.sign_one, hs]
  simp only [one_smul, Units.smul_def, Units.val_neg, Units.val_one,
    neg_one_smul, sub_eq_add_neg]
example :
    exteriorPower.unshuffle ℤ V 1 1 (exteriorPower.ιMulti ℤ 2 ![e 0, e 1]) =
      a ⊗ₜ[ℤ] b - b ⊗ₜ[ℤ] a := unshuffle_two

example :
    exteriorPower.unshuffle ℤ V 0 0
      (exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → V)) =
      exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → V) ⊗ₜ[ℤ]
        exteriorPower.ιMulti ℤ 0 (Fin.elim0 : Fin 0 → V) := by
  letI : Subsingleton (Equiv.Perm.ModSumCongr (Fin 0) (Fin 0)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b (fun σ τ =>
      congrArg (fun ρ => (Quotient.mk'' ρ :
        Equiv.Perm.ModSumCongr (Fin 0) (Fin 0))) (Equiv.ext (fun i => by
          cases i with
          | inl j => exact j.elim0
          | inr j => exact j.elim0)))⟩
  classical
  rw [exteriorPower.unshuffle_apply_ιMulti]
  refine (Finset.sum_eq_single_of_mem
    (Quotient.mk'' (1 : Equiv.Perm (Fin 0 ⊕ Fin 0))) (Finset.mem_univ _)
    (fun σ _ hne => (hne (Subsingleton.elim _ _)).elim)).trans ?_
  rw [exteriorPower.unshuffle_summand_representative]
  simp only [Equiv.Perm.sign_one, one_smul]
  congr 1 <;> apply congrArg (exteriorPower.ιMulti ℤ 0) <;> exact Subsingleton.elim _ _

/-- With no slot, no fixed-vector relation is generated. -/
example : exteriorPower.fixedSlotWords (R := ℤ) (e 0) 0 = ⊥ :=
  exteriorPower.fixedSlotWords_zero (R := ℤ) (e 0)

/-- In degree one, the fixed integral basis vector spans exactly its own word. -/
example : exteriorPower.fixedSlotWords (R := ℤ) (e 0) 1 = Submodule.span ℤ {a} := by
  rw [exteriorPower.fixedSlotWords_eq_span]
  apply congrArg (Submodule.span ℤ)
  apply Set.ext
  intro z
  change (∃ (v : Fin 1 → V) (i : Fin 1), v i = e 0 ∧ z = exteriorPower.ιMulti ℤ 1 v) ↔
    z = a
  constructor
  · rintro ⟨v, i, hi, hz⟩
    have hv : v = (fun _ : Fin 1 => e 0) := by
      funext j
      have hji : j = i := Subsingleton.elim _ _
      simpa only [hji] using hi
    exact hz.trans (congrArg (exteriorPower.ιMulti ℤ 1) hv)
  · intro hz
    exact ⟨(fun _ : Fin 1 => e 0), 0, rfl, hz⟩

private abbrev degreeTwoWord : ⋀[ℤ]^2 V := exteriorPower.ιMulti ℤ 2 ![e 0, e 1]

/-- The actual degree-two graded diagonal reconstructs the four ordered coproduct terms. -/
example :
    ExteriorAlgebra.degreeTensorReconstruction ℤ V 2
        (ExteriorAlgebra.diagonalLinear ℤ V (degreeTwoWord : E)) =
      (ExteriorAlgebra.ι ℤ (e 0) * ExteriorAlgebra.ι ℤ (e 1)) ⊗ₜ[ℤ] (1 : E) +
      ExteriorAlgebra.ι ℤ (e 0) ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ (e 1) -
      ExteriorAlgebra.ι ℤ (e 1) ⊗ₜ[ℤ] ExteriorAlgebra.ι ℤ (e 0) +
      (1 : E) ⊗ₜ[ℤ] (ExteriorAlgebra.ι ℤ (e 0) * ExteriorAlgebra.ι ℤ (e 1)) := by
  rw [← ExteriorAlgebra.coproduct_eq_diagonalLinear]
  rw [ExteriorAlgebra.coproduct_degreeTensorReconstruction ℤ V 2 degreeTwoWord]
  have hword : (degreeTwoWord : E) = ExteriorAlgebra.ι ℤ (e 0) *
      ExteriorAlgebra.ι ℤ (e 1) := by
    change ExteriorAlgebra.ιMulti ℤ 2 ![e 0, e 1] = _
    simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, Matrix.vecTail]
  rw [hword, ExteriorAlgebra.coproduct_ι_mul, ExteriorAlgebra.coproduct_ι]
  simp only [map_add, ExteriorAlgebra.signedInsertion_tmul, one_mul, mul_one,
    map_one, CliffordAlgebra.involute_ι, TensorProduct.neg_tmul]
  abel

end IntegralExteriorCoalgebraTests

namespace ModularExteriorCoalgebraTests
private abbrev R := ZMod 2
private abbrev V := Fin 2 → R
private def e (i : Fin 2) : V := Pi.single i 1
example :
    ExteriorAlgebra.koszulSwap R V
      ((exteriorPower.ιMulti R 1 (fun _ => e 0) : ExteriorAlgebra R V) ⊗ₜ[R]
        (exteriorPower.ιMulti R 1 (fun _ => e 1) : ExteriorAlgebra R V)) =
      (exteriorPower.ιMulti R 1 (fun _ => e 1) : ExteriorAlgebra R V) ⊗ₜ[R]
        (exteriorPower.ιMulti R 1 (fun _ => e 0) : ExteriorAlgebra R V) := by
  rw [ExteriorAlgebra.koszulSwap_tmul]
  have hs : (-1 : R) = 1 := by decide
  simp only [hs, one_pow, one_smul]
end ModularExteriorCoalgebraTests
