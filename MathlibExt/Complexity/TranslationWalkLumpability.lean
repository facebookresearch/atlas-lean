/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The partitions respected by all random translations of the binary cube are coset partitions.**
A label map on a finite binary cube defines the partition by its equal-label fibers. For a
probability law on shifts, require the probability of the next label to depend only on the
current label. This holds for every law precisely when equal labels are preserved by each
single shift, equivalently when two inputs agree in label exactly if their difference lies
in a fixed subgroup. That subgroup is unique and is the fiber of the origin.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 3.24, p. 77, sets up input translation. The classification of
partitions giving a well-defined quotient for every cube translation step law as cosets of one
subgroup, already forced by testing point masses, is proved here. -/
theorem translation_walk_lumpability {n : ℕ} {C : Type*} [DecidableEq C]
    (label : (Fin n → ZMod 2) → C) :
    let G := Fin n → ZMod 2
    let row := fun (p : G → ℝ) x c => ∑ z,if label (x+z)=c then p z else 0
    let all := ∀ p : G → ℝ,(∀ z,0≤p z) → (∑ z,p z)=1 →
      ∀ x y,label x=label y → row p x=row p y
    let stable := ∀ x y,label x=label y → ∀ z,label (x+z)=label (y+z)
    let cosets := fun H : AddSubgroup G => ∀ x y,label x=label y ↔ x-y∈H
    (all ↔ stable) ∧ (stable ↔ ∃! H,cosets H) ∧
      ∀ H,cosets H → ∀ z : G,z∈H ↔ label z=label 0 := by
  classical
  intro G row all stable cosets
  have fiber H (h : cosets H) z : z∈H ↔ label z=label 0 := by simpa using (h z 0).symm
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fiber⟩
  · intro a x y eq z; let p := fun j : G => if j=z then (1:ℝ) else 0
    have law := congrFun (a p (fun _ => by dsimp only [p]; split_ifs <;> norm_num)
      (by simp [p]) x y eq) (label (x+z))
    have single k c : row p k c=if label (k+z)=c then 1 else 0 := by
      dsimp only [row,p]; rw [sum_eq_single z]
      · simp
      · intro j _ ne; simp [ne]
      · simp
    rw [single,single,ite_eq_left rfl] at law
    by_contra ne; rw [ite_eq_right (Ne.symm ne)] at law; norm_num at law
  · intro st p _ _ x y eq; funext c; dsimp only [row]; simp_rw [st x y eq]
  · intro st
    let H : AddSubgroup G :=
      { carrier := {z | label z=label 0}
        zero_mem' := rfl
        add_mem' := by
          intro u v hu hv; change label u=label 0 at hu; change label v=label 0 at hv
          simpa [hv] using st u 0 hu v
        neg_mem' := by
          intro u hu; change label u=label 0 at hu; simpa using (st u 0 hu (-u)).symm }
    have ok : cosets H := by
      intro x y; change label x=label y ↔ label (x-y)=label 0
      constructor
      · intro e; simpa [sub_eq_add_neg] using st x y e (-y)
      · intro e; simpa using st (x-y) 0 e y
    exact ⟨H,ok,fun J hj => AddSubgroup.ext fun z => (fiber J hj z).trans (fiber H ok z).symm⟩
  · rintro ⟨H,ok,_⟩ x y e z; apply (ok _ _).mpr; simpa using (ok x y).mp e

end BooleanCube
