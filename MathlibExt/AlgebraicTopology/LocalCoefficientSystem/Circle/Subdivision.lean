/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Tree
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

/-!
# Descending a subdivided edge to the base circle
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A] (T : A ≃ₗ[ℤ] A) (d : ℕ)

abbrev returnMap : (Fin (d + 1) → A) →ₗ[ℤ] A :=
  ∑ i : Fin (d + 1), (T ^ (-(i.val : ℤ))).toLinearMap.comp (LinearMap.proj i)

lemma return_apply (x : Fin (d + 1) → A) : returnMap T d x = ∑ i, (T ^ (-(i.val : ℤ))) (x i) := by
  simp [returnMap, LinearMap.sum_apply]

private lemma retreat_succ (r : ℕ) (a : A) : T ((T ^ (-(r + 1 : ℤ))) a) = (T ^ (-(r : ℤ))) a := by
  change (T * T ^ (-(r + 1 : ℤ))) a = _
  have h := congrArg (fun i : ℤ => T ^ i) (show 1 + -(↑r + 1 : ℤ) = -(r : ℤ) by omega)
  change T ^ (1 + -(↑r + 1 : ℤ)) = T ^ (-(r : ℤ)) at h
  rw [zpow_add, zpow_one] at h; rw [h]

private lemma return_last (a : A) : (T ^ (-(d : ℤ))) ((T ^ (d + 1)) a) = T a := by
  change (T ^ (-(d : ℤ)) * T ^ (d + 1)) a = _
  rw [← zpow_natCast, ← zpow_add, show -(d:ℤ)+(↑(d + 1 : ℕ) : ℤ) = 1 by omega, zpow_one]

lemma return_step (x : Fin (d + 1) → A) : returnMap T d (stepMap (rotate T d) x) =
    stepMap T (returnMap T d x) := by
  change returnMap T d (rotate T d x - x) = T (returnMap T d x) - returnMap T d x
  rw [map_sub]; congr 1; rw [return_apply, return_apply]
  rw [Fin.sum_univ_castSucc (fun i : Fin (d + 1) => (T ^ (-(i.val : ℤ))) (rotate T d x i)),
    Fin.sum_univ_succ (fun i : Fin (d + 1) => (T ^ (-(i.val : ℤ))) (x i))]
  simp only [rotate_cast, rotate_last, Fin.val_castSucc, Fin.val_last, Fin.val_succ, Fin.val_zero,
    Nat.cast_zero, neg_zero, zpow_zero, one_apply_eq_self, map_add, map_sum, Nat.cast_succ,
    retreat_succ, return_last, add_comm]

abbrev expand : A →ₗ[ℤ] (Fin (d + 1) → A) :=
  LinearMap.pi (Fin.cases LinearMap.id (fun _ => (T ^ (d + 1)).toLinearMap))
abbrev vertex : A →ₗ[ℤ] (Fin (d + 1) → A) := LinearMap.pi (Fin.cases LinearMap.id (fun _ => 0))

private lemma rotate_expand (a : A) (i : Fin (d + 1)) :
    rotate T d (expand T d a) i = (T ^ (d + 1)) a := by
  induction i using Fin.lastCases with
  | last => exact rotate_last ..
  | cast i => exact rotate_cast ..

lemma expand_step (a : A) :
    stepMap (rotate T d) (expand T d a) = vertex (A := A) d (stepMap (T ^ (d + 1)) a) := by
  funext i; change rotate T d (expand T d a) i - _ = _; rw [rotate_expand]
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact sub_self _

lemma return_vertex (a : A) : returnMap T d (vertex (A := A) d a) = a := by
  rw [return_apply, Fin.sum_univ_succ]; simp [vertex]

private lemma retreat_expand (i : Fin d) (a : A) :
    (T ^ (-(i.succ.val : ℤ))) (expand T d a i.succ) = (T ^ i.rev.succ.val) a := by
  change (T ^ (-(i.succ.val : ℤ)) * T ^ (d + 1)) a = _
  rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]; congr 2
  simp only [Fin.val_succ, Nat.cast_succ, Fin.val_rev]; omega

lemma return_expand (a : A) : returnMap T d (expand T d a) = normMap T (d + 1) a := by
  rw [return_apply, norm_apply, ← Fin.sum_univ_eq_sum_range]
  rw [Fin.sum_univ_succ (fun i : Fin (d + 1) => (T ^ (-(i.val : ℤ))) (expand T d a i)),
    Fin.sum_univ_succ (fun i : Fin (d + 1) => (T ^ i.val) a)]
  simp only [retreat_expand, Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero, pow_zero,
    one_apply_eq_self]; congr 1
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin d => (T ^ i.succ.val) a)

variable {c : ComplexShape ℕ} {i j : ℕ} (h : c.Rel i j) (ne : i ≠ j)

def expandTree := squareMap (T ^ (d + 1)) (rotate T d) h ne (expand T d) (vertex (A := A) d)
  (expand_step T d)
def descendSheets := squareMap (rotate T d) T h ne (returnMap T d) (returnMap T d)
  fun x => (return_step T d x).symm

/-- **The coarse-to-base cellular map is subdivision followed by descent of all sheets.**
For a degree-$(d+1)$ circle cover, expanding the coarse model in the fine cells and descending
sheet $r$ by $T^{-r}$ induces the cellular square with $N_{d+1}$ at the source of the
differential and the identity at its target.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the sign line. -/
theorem expand_descend :
    expandTree T d h ne ≫ descendSheets T d h ne = longEdge T h ne (d + 1) := by
  apply from_double_hom_ext
  · apply ModuleCat.hom_ext; ext x : 1
    obtain ⟨a, rfl⟩ := (source (T ^ (d + 1)) h).toLinearEquiv.symm.surjective x
    let z := (source (T ^ (d + 1)) h).inv a
    change (descendSheets T d h ne).f i ((expandTree T d h ne).f i z) =
      (longEdge T h ne (d + 1)).f i z
    have v : (expandTree T d h ne).f i z = (source (rotate T d) h).inv (expand T d a) :=
      map_source (T ^ (d + 1)) (rotate T d) h ne _ _ _ a
    rw [v]; apply (map_source (rotate T d) T h ne (returnMap T d) (returnMap T d) _ _).trans
    rw [return_expand]
    exact (map_source (T ^ (d + 1)) T h ne (normMap T (d + 1)) LinearMap.id _ a).symm
  · apply ModuleCat.hom_ext; ext x : 1
    obtain ⟨a, rfl⟩ := (target (T ^ (d + 1)) h ne).toLinearEquiv.symm.surjective x
    let z := (target (T ^ (d + 1)) h ne).inv a
    change (descendSheets T d h ne).f j ((expandTree T d h ne).f j z) =
      (longEdge T h ne (d + 1)).f j z
    have v : (expandTree T d h ne).f j z = (target (rotate T d) h ne).inv (vertex (A := A) d a) :=
      map_target (T ^ (d + 1)) (rotate T d) h ne _ _ _ a
    rw [v]; apply (map_target (rotate T d) T h ne (returnMap T d) (returnMap T d) _ _).trans
    rw [return_vertex]
    exact (map_target (T ^ (d + 1)) T h ne (normMap T (d + 1)) LinearMap.id _ a).symm

end CellularTopology.CircleMonodromy
