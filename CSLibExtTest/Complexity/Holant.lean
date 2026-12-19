/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.Holant

/-!
# Tests for Holant problems and planar matchgates

`ExactOne` is `1` on a single true variable and `0` when no variable is true, and each
`exactOne n` is an `ExactOne` signature. The apex extension keeps the edges of the graph and
joins the new vertex exactly to the chosen vertices. The drawing of a planar matchgate makes its
apex extension planar. The points `(1, 0)`, `(0, 1)` and `(-1, 0)` lie in counterclockwise order
around the origin, and listed as `(1, 0)`, `(-1, 0)`, `(0, 1)` they do not. The empty signature
grid has Holant value `1`.
-/

namespace Cslib.Complexity.HolantTests

open Cslib.Complexity.Holant

private theorem exactOne_single_true : exactOne 1 (fun _ => true) = 1 := by
  simp [exactOne]

private theorem exactOne_all_false (n : ℕ) : exactOne n (fun _ => false) = 0 := by
  simp [exactOne]

private theorem exactOne_mem_exactOneSignatures (n : ℕ) :
    (⟨n, exactOne n⟩ : Signature) ∈ exactOneSignatures :=
  ⟨n, rfl⟩

private theorem withApex_adj_some {V : Type*} (G : SimpleGraph V) (X : Set V) (v w : V) :
    (withApex G X).Adj (some v) (some w) ↔ G.Adj v w := by
  simp only [withApex, SimpleGraph.fromRel_adj, ne_eq, Option.some.injEq]
  exact ⟨fun ⟨_, h⟩ => h.elim id fun h' => h'.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

private theorem withApex_adj_none_some {V : Type*} (G : SimpleGraph V) (X : Set V) (w : V) :
    (withApex G X).Adj none (some w) ↔ w ∈ X := by
  simp [withApex]

private theorem isPlanar_withApex {V : Type*} [Finite V] {k : ℕ} (Γ : PlanarMatchgate V k) :
    (withApex Γ.graph (Set.range Γ.external)).IsPlanar := by
  obtain ⟨f, hf, hseg, -⟩ := Γ.planar
  exact Or.inr ⟨f, hf, fun _ _ h => hf.ne h.ne, hseg⟩

private theorem arg_one_zero : Complex.arg ⟨1, 0⟩ = 0 := by
  rw [show (⟨1, 0⟩ : ℂ) = 1 from Complex.ext (by simp) (by simp), Complex.arg_one]

private theorem arg_zero_one : Complex.arg ⟨0, 1⟩ = Real.pi / 2 := by
  rw [show (⟨0, 1⟩ : ℂ) = Complex.I from Complex.ext (by simp) (by simp), Complex.arg_I]

private theorem arg_neg_one_zero : Complex.arg ⟨-1, 0⟩ = Real.pi := by
  rw [show (⟨-1, 0⟩ : ℂ) = -1 from Complex.ext (by simp) (by simp), Complex.arg_neg_one]

private theorem toIcoMod_zero_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 2 * Real.pi) :
    toIcoMod Real.two_pi_pos 0 x = x :=
  (toIcoMod_eq_self Real.two_pi_pos).2 ⟨h0, by simpa using h1⟩

private theorem isCCWAround_ccw :
    IsCCWAround ((0, 0) : ℝ × ℝ) ![((1 : ℝ), (0 : ℝ)), (0, 1), (-1, 0)] := by
  have hπ := Real.pi_pos
  refine ⟨0, ?_⟩
  have h : (fun i : Fin 3 => toIcoMod Real.two_pi_pos 0 (Complex.arg
      ⟨(![((1 : ℝ), (0 : ℝ)), (0, 1), (-1, 0)] i).1 - ((0, 0) : ℝ × ℝ).1,
        (![((1 : ℝ), (0 : ℝ)), (0, 1), (-1, 0)] i).2 - ((0, 0) : ℝ × ℝ).2⟩)) =
      ![0, Real.pi / 2, Real.pi] := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_zero]
      rw [arg_one_zero, toIcoMod_zero_eq le_rfl (by linarith)]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero]
      rw [arg_zero_one, toIcoMod_zero_eq (by linarith) (by linarith)]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, sub_zero]
      rw [arg_neg_one_zero, toIcoMod_zero_eq (by linarith) (by linarith)]
  rw [h]
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith

private theorem not_isCCWAround_cw :
    ¬IsCCWAround ((0, 0) : ℝ × ℝ) ![((1 : ℝ), (0 : ℝ)), (-1, 0), (0, 1)] := by
  rintro ⟨θ, hθ⟩
  have hπ := Real.pi_pos
  have h01 := hθ (show (0 : Fin 3) < 1 by decide)
  have h12 := hθ (show (1 : Fin 3) < 2 by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero, arg_one_zero,
    arg_zero_one, arg_neg_one_zero] at h01 h12
  have m0 := toIcoMod_mem_Ico Real.two_pi_pos θ 0
  have m1 := toIcoMod_mem_Ico Real.two_pi_pos θ Real.pi
  have m2 := toIcoMod_mem_Ico Real.two_pi_pos θ (Real.pi / 2)
  have e0 := toIcoMod_sub_self_eq_mul Real.two_pi_pos θ 0
  have e1 := toIcoMod_sub_self_eq_mul Real.two_pi_pos θ Real.pi
  have e2 := toIcoMod_sub_self_eq_mul Real.two_pi_pos θ (Real.pi / 2)
  set u0 := toIcoMod Real.two_pi_pos θ 0
  set u1 := toIcoMod Real.two_pi_pos θ Real.pi
  set u2 := toIcoMod Real.two_pi_pos θ (Real.pi / 2)
  set n0 := toIcoDiv Real.two_pi_pos θ 0
  set n1 := toIcoDiv Real.two_pi_pos θ Real.pi
  set n2 := toIcoDiv Real.two_pi_pos θ (Real.pi / 2)
  obtain ⟨m0l, m0r⟩ := m0
  obtain ⟨m1l, m1r⟩ := m1
  obtain ⟨m2l, m2r⟩ := m2
  have k1 : n1 - n0 = 0 := by
    have hlo : ((n1 - n0 : ℤ) : ℝ) < 1 := by push_cast; nlinarith
    have hhi : (-1 : ℝ) < ((n1 - n0 : ℤ) : ℝ) := by push_cast; nlinarith
    have : n1 - n0 < 1 := by exact_mod_cast hlo
    have : -1 < n1 - n0 := by exact_mod_cast hhi
    omega
  have k2 : n2 - n0 = 0 := by
    have hlo : ((n2 - n0 : ℤ) : ℝ) < 1 := by push_cast; nlinarith
    have hhi : (-1 : ℝ) < ((n2 - n0 : ℤ) : ℝ) := by push_cast; nlinarith
    have : n2 - n0 < 1 := by exact_mod_cast hlo
    have : -1 < n2 - n0 := by exact_mod_cast hhi
    omega
  have c1 : (n1 : ℝ) = n0 := by exact_mod_cast (sub_eq_zero.1 k1)
  have c2 : (n2 : ℝ) = n0 := by exact_mod_cast (sub_eq_zero.1 k2)
  rw [c1] at e1
  rw [c2] at e2
  linarith

/-- The signature grid with no vertices and no edges. -/
private def emptyGrid : SignatureGrid Empty Empty where
  deg := fun v => v.elim
  incident := fun v => v.elim
  two_ends := fun e => e.elim
  signature := fun v => v.elim

private theorem holant_emptyGrid : emptyGrid.holant = 1 := by
  simp [SignatureGrid.holant]

end Cslib.Complexity.HolantTests
