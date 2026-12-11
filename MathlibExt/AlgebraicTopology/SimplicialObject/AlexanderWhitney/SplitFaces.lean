/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.FaceComposition
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Crossover
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel

/-! # Signed face sum for the Alexander–Whitney pairing

The face calculation for the cup coboundary uses only the simplicial identities and the
coefficient arithmetic. It applies equally to evaluations of absolute and relative cochains.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace AlgebraicTopology.AlexanderWhitney

universe u

variable {R : Type u} [NonUnitalNonAssocRing R]

theorem splitFaces (S : SSet.{u}) {p q : ℕ} (α : S _⦋p⦌ → R) (β : S _⦋q⦌ → R)
    (σ : S _⦋p + q + 1⦌) :
    (∑ i : Fin (p + q + 2), (-1 : ℤ) ^ i.val •
      (α (frontFace S (q := q) rfl (S.δ i σ)) * β (backFace S (p := p) rfl (S.δ i σ)))) =
    (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      (α (S.δ i (frontFace S (q := q) (by omega) σ)) *
        β (backFace S (p := p + 1) (by omega) σ))) +
    (-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.val •
      (α (frontFace S (q := q + 1) rfl σ) * β (S.δ j (backFace S (p := p) rfl σ))) := by
  let F (i : Fin (p + q + 2)) :=
    α (frontFace S (q := q) rfl (S.δ i σ)) * β (backFace S (p := p) rfl (S.δ i σ))
  let L (i : Fin (p + 2)) := α (S.δ i (frontFace S (q := q) (by omega) σ)) *
    β (backFace S (p := p + 1) (by omega) σ)
  let M (j : Fin (q + 2)) := α (frontFace S (q := q + 1) rfl σ) *
    β (S.δ j (backFace S (p := p) rfl σ))
  have hL (i : Fin (p + 1)) : F ⟨i.val, by omega⟩ = L i.castSucc := by
    exact congrArg₂ (fun s t => α s * β t)
      (ConcreteCategory.congr_hom (frontFace_comp_delta S p q i.castSucc) σ).symm
      (ConcreteCategory.congr_hom (S.δ_δ₀Iter (n := q) p ⟨i.val, by omega⟩) σ)
  have hM (j : Fin (q + 1)) : F ⟨p + 1 + j.val, by omega⟩ = M j.succ := by
    exact congrArg₂ (fun s t => α s * β t)
      (ConcreteCategory.congr_hom (delta_comp_frontFace S p q j) σ)
      (ConcreteCategory.congr_hom (S.δ_δ₀Iter' (n := q) j.succ p
        ⟨p + 1 + j.val, by omega⟩ (m := p + q) (by omega) (by simp; omega)) σ)
  have hc : L (Fin.last _) = M 0 := by
    exact congrArg₂ (fun s t => α s * β t)
      (ConcreteCategory.congr_hom (frontFace_last_crossover S p q) σ)
      (ConcreteCategory.congr_hom (S.δ₀Iter_succ' (n := q) (m := p + q + 1) p) σ)
  change (∑ i, (-1 : ℤ) ^ i.val • F i) = (∑ i, (-1 : ℤ) ^ i.val • L i) +
    (-1 : ℤ) ^ p • ∑ j, (-1 : ℤ) ^ j.val • M j
  -- The shared face is counted at the end of the left sum and the start of the right.
  let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
  rw [← e.sum_comp (fun i => (-1 : ℤ) ^ i.val • F i), Fin.sum_univ_add,
    Fin.sum_univ_castSucc (fun i => (-1 : ℤ) ^ i.val • L i),
    Fin.sum_univ_succ (fun j => (-1 : ℤ) ^ j.val • M j)]
  change (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • F ⟨i.val, _⟩) +
    (∑ j : Fin (q + 1), (-1 : ℤ) ^ (p + 1 + j.val) • F ⟨p + 1 + j.val, _⟩) = _
  simp only [hL, hM, hc, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero,
    one_smul, smul_add, Finset.smul_sum, smul_smul, ← pow_add]
  simp only [show ∀ j : ℕ, p + 1 + j = p + (j + 1) by omega, pow_succ (-1 : ℤ) p,
    mul_neg_one, neg_smul]
  abel

end AlgebraicTopology.AlexanderWhitney
