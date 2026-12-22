/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hyperspace.BinaryPrefixLimit
import Mathlib.Tactic

open Set Function Topology TopologicalSpace VietorisLimit

namespace VietorisLimitTest

-- The coordinate images can all be proper subsets of noncompact stages. Every strict
-- bonding map in this tower of real lines is constant, and the unique thread is zero.
private def collapse {i j : ℕ} (_h : i ≤ j) : C(ℝ, ℝ) :=
  if i = j then ContinuousMap.id ℝ else ContinuousMap.const ℝ 0

private instance collapseSystem : InverseSystem (fun i j (h : i ≤ j) (x : ℝ) ↦ collapse h x) where
  map_self x := by simp [collapse]
  map_map := by
    intro k j i h g x; by_cases e : k = j; · subst j; simp [collapse]
    by_cases e' : j = i; · subst i; simp [collapse]
    have k_ne : k ≠ i := by omega
    simp [collapse,e,e',k_ne]

local notation "L" => InverseLimit.carrier (fun i j (h : i ≤ j) (x : ℝ) ↦ collapse h x)
local notation "Sh" => InverseLimit.carrier
  (fun i j (h : i ≤ j) ↦ Compacts.map (collapse h) (ContinuousMap.continuous (collapse h)))

example : ¬ Surjective (collapse (show 0 ≤ 1 by decide)) ∧
    ∃ e : Compacts L ≃ₜ Sh, e ⊥ = ⟨fun _ ↦ ⊥,by intro i j h; apply Compacts.ext; exact image_empty _⟩ ∧
    ∀ (x : L) (n : ℕ), x.val n = 0 := by
  obtain ⟨e,he,_⟩ := reconstruction (@collapse)
  refine ⟨fun sur ↦ ?_,e,?_,?_⟩
  · obtain ⟨u,hu⟩ := sur 1; norm_num [collapse] at hu
  · rw [he]; apply Subtype.ext; funext; apply Compacts.ext; exact image_empty _
  · intro x n; have h := x.prop (Nat.le_succ n)
    simpa [collapse,Nat.ne_of_lt (Nat.lt_succ_self n)] using h.symm

-- Undirected index, actual compatible tuple carrier: on a two-object diagram with no
-- arrows between distinct objects, diagonal and antidiagonal pairs have identical shadows.
private inductive Vertex | left | right deriving DecidableEq

private instance vertexPreorder : Preorder Vertex where
  le := Eq
  le_refl := Eq.refl
  le_trans _ _ _ := Eq.trans

private def edge {i j : Vertex} (_ : i ≤ j) := ContinuousMap.id Bool
local notation "F" => InverseLimit.carrier (fun i j (h : i ≤ j) (x : Bool) ↦ edge h x)

example : (¬ IsDirectedOrder Vertex) ∧ ∃ A B : Compacts F, A ≠ B ∧ shadows (@edge) A =
    shadows (@edge) B := by
  let pt (a b : Bool) : F := ⟨fun i ↦ if i = .right then b else a,by intro i j h; cases h; rfl⟩
  let A : Compacts F := ⟨{pt false false,pt true true},(finite_singleton _).insert _ |>.isCompact⟩
  let B : Compacts F := ⟨{pt false true,pt true false},(finite_singleton _).insert _ |>.isCompact⟩
  refine ⟨fun hd ↦ ?_,A,B,?_,?_⟩
  · obtain ⟨k,h₁,h₂⟩ := exists_ge_ge Vertex.left Vertex.right
    exact Vertex.noConfusion ((show .left = k from h₁).trans (show .right = k from h₂).symm)
  · intro e; have ha : pt false false ∈ A := Or.inl rfl
    have hb : pt false false ∈ B := e ▸ ha
    change pt false false = pt false true ∨ pt false false = pt true false at hb
    rcases hb with h | h
    · exact Bool.noConfusion (congrArg (fun t : F ↦ t.val .right) h)
    · exact Bool.noConfusion (congrArg (fun t : F ↦ t.val .left) h)
  · apply Subtype.ext; funext i; apply Compacts.ext
    change (fun t : F ↦ t.val i) '' ({pt false false,pt true true} : Set F) =
      (fun t : F ↦ t.val i) '' {pt false true,pt true false}
    cases i <;> ext x <;> simp [pt,or_comm]

-- The bound detects zero capacity, including empty ambient stages.
example {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] {X : ι → Type*}
    (f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i) (S : Set (InverseLimit.carrier f)) :
    S = ∅ ↔ ∀ i, (fun x : InverseLimit.carrier f ↦ x.val i) '' S = ∅ := by
  have h := capacity f S 0; simpa only [Nat.cast_zero,nonpos_iff_eq_zero,encard_eq_zero] using h

-- The real prefix spaces need not be compact. Reconstruct the compatible family of
-- closed unit cubes as a continuum; every cube point really lifts to a global thread.
private def trunc {i j : ℕ} (h : i ≤ j) : C(Fin j → ℝ, Fin i → ℝ) :=
  ⟨fun v k ↦ v (Fin.castLE h k),continuous_pi fun k ↦ continuous_apply (Fin.castLE h k)⟩

private instance truncSystem : InverseSystem (fun i j (h : i ≤ j) (v : Fin j → ℝ) ↦ trunc h v) :=
  ⟨fun _ _ ↦ rfl,fun _ _ _ _ _ _ ↦ rfl⟩

local notation "P" => InverseLimit.carrier (fun i j (h : i ≤ j) v ↦ trunc h v)

example : ∃ K : Compacts P, IsConnected (K : Set P) ∧
    (∀ x : P, x ∈ K ↔ ∀ n (k : Fin n), x.val n k ∈ Icc (0 : ℝ) 1) ∧
    ∀ n, (fun x : P ↦ x.val n) '' (K : Set P) = univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) 1) := by
  let box (n : ℕ) : Compacts (Fin n → ℝ) := ⟨univ.pi fun _ ↦ Icc 0 1,isCompact_univ_pi fun _ ↦
    isCompact_Icc⟩
  have compat {i j : ℕ} (h : i ≤ j) : (box j).map (trunc h) (trunc h).continuous = box i := by
    apply Compacts.ext; ext v; constructor
    · rintro ⟨w,hw,rfl⟩ k _; exact hw _ trivial
    · intro hv; let w (k : Fin j) := if hk : k.val < i then v ⟨k.val,hk⟩ else 0
      refine ⟨w,?_,?_⟩
      · intro k _; dsimp only [w]; split_ifs with hk
        · exact hv _ trivial
        · exact ⟨le_rfl,zero_le_one⟩
      · funext k; change w (Fin.castLE h k) = v k; simp [w,k.prop]
  obtain ⟨e,he,inv⟩ := reconstruction (@trunc)
  let B := (⟨box,fun _ _ h ↦ compat h⟩ : InverseLimit.carrier
    (fun i j (h : i ≤ j) ↦ Compacts.map (trunc h) (trunc h).continuous))
  let K := e.symm B; have eq : shadows (@trunc) K = B := (he K).symm.trans (e.apply_symm_apply B)
  have images (n : ℕ) : ((shadows (@trunc) K).val n : Set (Fin n → ℝ)) = box n := by rw [eq]
  refine ⟨K,(connected (@trunc) K).mpr (fun n ↦ ?_),fun x ↦ ?_,fun n ↦ images n⟩
  · rw [images n]; exact isConnected_univ_pi.mpr (fun _ ↦ isConnected_Icc zero_le_one)
  · rw [inv]; exact forall_congr' (fun n ↦ by change (∀ k ∈ (univ : Set (Fin n)), _) ↔ _; simp)

end VietorisLimitTest
