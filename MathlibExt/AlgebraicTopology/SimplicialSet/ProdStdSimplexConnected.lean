/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# Connectedness of products of standard simplices

The product `Δ[p] ⊗ Δ[q]` of two standard simplices is connected: its vertices are the pairs
`(i, j)`, and the order-preserving edge `(0, 0) ≤ (i, j)` joins the origin to every vertex. In
particular the cylinder `Δ[n] ⊗ Δ[1]`, the domain of every relative homotopy of `n`-simplices,
is connected. The standard simplex `Δ[n]` is connected by the edge `0 ≤ i`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

namespace prodStdSimplex

variable {p q : ℕ}

/-- The order-preserving map `Fin 2 → Fin (p + 1) × Fin (q + 1)` from the origin to `x`. -/
def originEdgeHom (x : Fin (p + 1) × Fin (q + 1)) : Fin 2 →o Fin (p + 1) × Fin (q + 1) where
  toFun i := if i = 0 then (0, 0) else x
  monotone' := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact ⟨Fin.zero_le _, Fin.zero_le _⟩
    · exact absurd hij (by decide)
    · exact le_rfl

/-- The origin `(0, 0)` of `Δ[p] ⊗ Δ[q]`. -/
def origin : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋0⦌ :=
  objEquiv.symm (OrderHom.const _ (0, 0))

/-- The edge of `Δ[p] ⊗ Δ[q]` from the origin to the vertex `x`. -/
def originEdge (x : Fin (p + 1) × Fin (q + 1)) : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋1⦌ :=
  objEquiv.symm (originEdgeHom x)

lemma δ_one_originEdge (x : Fin (p + 1) × Fin (q + 1)) :
    (Δ[p] ⊗ Δ[q] : SSet.{u}).δ 1 (originEdge x) = origin := by
  apply objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases j
  rfl

lemma δ_zero_originEdge (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋0⦌) :
    (Δ[p] ⊗ Δ[q] : SSet.{u}).δ 0 (originEdge (objEquiv z 0)) = z := by
  apply objEquiv.injective
  apply OrderHom.ext
  funext j
  fin_cases j
  rfl

/-- Every vertex of `Δ[p] ⊗ Δ[q]` lies in the connected component of the origin. -/
lemma π₀_mk_eq_origin (z : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋0⦌) :
    π₀.mk z = π₀.mk (origin (p := p) (q := q)) := by
  have h := π₀.sound (Edge.mk' (originEdge.{u} (objEquiv z 0)))
  rw [δ_one_originEdge, δ_zero_originEdge] at h
  exact h.symm

/-- The product of two standard simplices is connected. -/
instance isConnected (p q : ℕ) : (Δ[p] ⊗ Δ[q] : SSet.{u}).IsConnected := by
  rw [isConnected_iff]
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨origin⟩⟩
  induction a using π₀.rec with
  | mk a =>
    induction b using π₀.rec with
    | mk b => rw [π₀_mk_eq_origin a, π₀_mk_eq_origin b]

end prodStdSimplex

/-- The cylinder `Δ[n] ⊗ Δ[1]`, the domain of every relative homotopy of `n`-simplices, is
connected. -/
instance isConnected_stdSimplex_tensor_stdSimplex_one (n : ℕ) :
    (Δ[n] ⊗ Δ[1] : SSet.{u}).IsConnected :=
  prodStdSimplex.isConnected n 1

namespace stdSimplex

lemma δ_one_edge_zero {n : ℕ} (i : Fin (n + 1)) :
    (Δ[n] : SSet.{u}).δ 1 (edge n 0 i (Fin.zero_le _)) = obj₀Equiv.symm 0 := by
  apply obj₀Equiv.injective
  rfl

lemma δ_zero_edge_zero {n : ℕ} (i : Fin (n + 1)) :
    (Δ[n] : SSet.{u}).δ 0 (edge n 0 i (Fin.zero_le _)) = obj₀Equiv.symm i := by
  apply obj₀Equiv.injective
  rfl

/-- The standard simplex is connected. -/
instance isConnected (n : ℕ) : (Δ[n] : SSet.{u}).IsConnected := by
  have key : ∀ z : (Δ[n] : SSet.{u}) _⦋0⦌, π₀.mk z = π₀.mk (obj₀Equiv.symm 0) := fun z ↦ by
    have h := π₀.sound (Edge.mk' (edge.{u} n 0 (obj₀Equiv z) (Fin.zero_le _)))
    rw [δ_one_edge_zero, δ_zero_edge_zero, Equiv.symm_apply_apply] at h
    exact h.symm
  rw [isConnected_iff]
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨obj₀Equiv.symm 0⟩⟩
  induction a using π₀.rec with
  | mk a =>
    induction b using π₀.rec with
    | mk b => rw [key a, key b]

end stdSimplex

end SSet
