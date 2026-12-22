/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem.Circle.Maps
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The sheet sum before contracting the tree of a finite cover
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularTopology.CircleMonodromy
variable {A : Type} [AddCommGroup A] (T : A ≃ₗ[ℤ] A) (d : ℕ)

-- Chain sheet r is represented at vertex -r; the positive edge there goes to sheet r-1.
-- Cochains use the same representatives -r and the backwards edge, with the same array.
@[expose] def rotate : (Fin (d + 1) → A) ≃ₗ[ℤ] (Fin (d + 1) → A) where
  toFun x := Fin.lastCases ((T ^ (d + 1)) (x 0)) fun i => x i.succ
  invFun x := Fin.cases ((T ^ (d + 1)).symm (x (Fin.last d))) fun i => x i.castSucc
  left_inv x := funext fun i => Fin.cases (by simp) (fun j => by simp) i
  right_inv x := funext fun i => Fin.lastCases (by simp) (fun j => by simp) i
  map_add' x y := funext fun i => Fin.lastCases (by simp) (fun j => by simp) i
  map_smul' z x := funext fun i => Fin.lastCases (by simp) (fun j => by simp) i

abbrev lifted : A →ₗ[ℤ] (Fin (d + 1) → A) := LinearMap.pi fun i => (T ^ i.val).toLinearMap
abbrev foldVertices : (Fin (d + 1) → A) →ₗ[ℤ] A := ∑ i, LinearMap.proj i
abbrev cutEdge : (Fin (d + 1) → A) →ₗ[ℤ] A := LinearMap.proj 0

lemma rotate_last (x : (Fin (d + 1) → A)) : rotate T d x (Fin.last d) = (T ^ (d + 1)) (x 0) := by
  simp [rotate]
lemma rotate_cast (x : (Fin (d + 1) → A)) (i : Fin d) : rotate T d x i.castSucc = x i.succ := by
  simp [rotate]

lemma rotate_lifted (a : A) : stepMap (rotate T d) (lifted T d a) = lifted T d (stepMap T a) := by
  funext i; change rotate T d (lifted T d a) i - lifted T d a i = _
  induction i using Fin.lastCases with
  | last => rw [rotate_last]; change (T ^ (d + 1)) a - (T ^ d) a = (T ^ d) (T a - a)
            rw [map_sub, pow_succ]; rfl
  | cast i => rw [rotate_cast]; change (T ^ (i.val+1)) a - (T ^ i.val) a = (T ^ i.val) (T a - a)
              rw [map_sub, pow_succ]; rfl

lemma fold_step (x : (Fin (d + 1) → A)) : foldVertices (A := A) d (stepMap (rotate T d) x) =
    stepMap (T ^ (d + 1)) (x 0) := by
  change (foldVertices (A := A) d) (rotate T d x - x) = _; rw [map_sub]
  simp only [foldVertices, LinearMap.sum_apply, LinearMap.proj_apply]
  rw [Fin.sum_univ_castSucc (fun i => rotate T d x i), Fin.sum_univ_succ x]
  simp only [rotate_last, rotate_cast, step_apply]; abel

lemma fold_lifted (a : A) : foldVertices (A := A) d (lifted T d a) = normMap T (d + 1) a := by
  rw [norm_apply, ← Fin.sum_univ_eq_sum_range]; simp [foldVertices, LinearMap.sum_apply, lifted]

variable {c : ComplexShape ℕ} {i j : ℕ} (h : c.Rel i j) (ne : i ≠ j)

def allLifts := squareMap T (rotate T d) h ne (lifted T d) (lifted T d) (rotate_lifted T d)

def collapseTree :=
  squareMap (rotate T d) (T ^ (d + 1)) h ne (cutEdge (A := A) d) (foldVertices (A := A) d)
  fun x => (fold_step T d x).symm

/-- **The sheet map sums all lifts before collapsing the uncut edges.**
In the $(d+1)$-sheet model the fibre coordinates of a lifted coefficient $a$ are
$a,Ta,\ldots,T^da$. Collapsing the $d$ tree edges sums the vertex coordinates and retains the
cut-edge coordinate at zero. The resulting cellular map is the identity on the cut-edge
coordinate and $N_{d+1}$ on the summed coordinate.

Source: Derived here for the cellular model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 1, printed p. 336, for the sign line. The finite-sheet factorization is derived
here with the transfer convention of §3.G, printed p. 321. -/
theorem allLifts_collapse : allLifts T d h ne ≫ collapseTree T d h ne = sheets T h ne (d + 1) := by
  apply from_double_hom_ext
  · apply ModuleCat.hom_ext; ext x : 1
    obtain ⟨a, rfl⟩ := (source T h).toLinearEquiv.symm.surjective x
    let z := (source T h).inv a
    change (collapseTree T d h ne).f i ((allLifts T d h ne).f i z) = (sheets T h ne (d + 1)).f i z
    have v : (allLifts T d h ne).f i z = (source (rotate T d) h).inv (lifted T d a) :=
      map_source T (rotate T d) h ne _ _ _ a
    rw [v]; exact (map_source (rotate T d) (T ^ (d + 1)) h ne (cutEdge (A := A) d)
      (foldVertices (A := A) d) _ (lifted T d a)).trans
      (map_source T (T ^ (d + 1)) h ne LinearMap.id _ _ a).symm
  · apply ModuleCat.hom_ext; ext x : 1
    obtain ⟨a, rfl⟩ := (target T h ne).toLinearEquiv.symm.surjective x
    let z := (target T h ne).inv a
    change (collapseTree T d h ne).f j ((allLifts T d h ne).f j z) = (sheets T h ne (d + 1)).f j z
    have v : (allLifts T d h ne).f j z = (target (rotate T d) h ne).inv (lifted T d a) :=
      map_target T (rotate T d) h ne _ _ _ a
    rw [v]; apply (map_target (rotate T d) (T ^ (d + 1)) h ne (cutEdge (A := A) d)
      (foldVertices (A := A) d) _ (lifted T d a)).trans
    rw [fold_lifted]; exact (map_target T (T ^ (d + 1)) h ne LinearMap.id _ _ a).symm

end CellularTopology.CircleMonodromy
