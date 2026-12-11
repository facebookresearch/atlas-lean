/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.CiarletFiniteElement
import Mathlib.Tactic.NormNum

/-! # Tests for Ciarlet finite elements and local interpolation -/

namespace MathlibExtTest.Analysis.Numerical.CiarletFiniteElement

open Set MathlibExt.Analysis.Numerical
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain

private def constantMap {K : Type*} : ℝ →ₗ[ℝ] (K → ℝ) :=
  LinearMap.pi fun _ : K => LinearMap.id

private def pointDof {K : Type*} (x : K) : LinearMap.range (constantMap (K := K)) →ₗ[ℝ] ℝ :=
  (LinearMap.proj x).comp (LinearMap.range (constantMap (K := K))).subtype

private theorem constant_eq_at {K : Type*} (v : LinearMap.range (constantMap (K := K)))
    (x y : K) : v.val x = v.val y := by
  obtain ⟨c, hc⟩ := v.property
  exact (congrFun hc x).symm.trans (congrFun hc y)

private noncomputable def constantElement {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (x : K) (hd : 1 ≤ d) (hn : (interior K).Nonempty)
    (hl : IsBoundedLipschitzDomain (interior K)) (hc : closure (interior K) = K) :
    CiarletFiniteElement d ℝ := by
  classical
  exact {
    dimension_pos := hd
    cell := K
    interior_nonempty := hn
    interior_lipschitz := hl
    closure_interior := hc
    localSpace := LinearMap.range constantMap
    dofs := {pointDof x}
    unisolvent := by
      let i : ({pointDof x} : Finset _) := ⟨pointDof x, Finset.mem_singleton_self _⟩
      constructor
      · intro v w h
        have he : v.val x = w.val x := congrFun h i
        apply Subtype.ext
        funext y
        exact (constant_eq_at v y x).trans (he.trans (constant_eq_at w x y))
      · intro a
        refine ⟨⟨constantMap (a i), ⟨a i, rfl⟩⟩, ?_⟩
        funext j
        have hj : j = i := Subtype.ext (Finset.mem_singleton.mp j.property)
        subst j
        rfl }

-- Interpolation from an extended point evaluation on all functions sends them to constants.
example {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (x y : K) (hd : 1 ≤ d)
    (hn : (interior K).Nonempty) (hl : IsBoundedLipschitzDomain (interior K))
    (hc : closure (interior K) = K) (f : K → ℝ) :
    let F := constantElement x hd hn hl hc
    let W : Submodule ℝ (F.cell → ℝ) := ⊤
    let extDof : F.dofs → W →ₗ[ℝ] ℝ := fun _ => (LinearMap.proj x).comp W.subtype
    (F.interpolant extDof ⟨f, Submodule.mem_top⟩).val y = f x := by
  classical
  intro F W extDof
  let i : F.dofs := ⟨pointDof x, Finset.mem_singleton_self _⟩
  let v := F.interpolant extDof ⟨f, Submodule.mem_top⟩
  have he : v.val x = f x := by
    change F.evaluationEquiv (F.evaluationEquiv.symm (fun _ => f x)) i = f x
    rw [LinearEquiv.apply_symm_apply]
  exact (constant_eq_at v y x).trans he

-- One nonzero coordinate functional cannot identify a two-dimensional local space.
example : ¬ Function.Bijective (evaluateDofs ({LinearMap.fst ℝ ℝ ℝ} : Finset ((ℝ × ℝ) →ₗ[ℝ] ℝ))) := by
  classical
  intro h
  have he : (0, 1) = ((0, 0) : ℝ × ℝ) := h.injective (by
    funext i
    have hi := Finset.mem_singleton.mp i.property
    change i.val (0, 1) = i.val (0, 0)
    rw [hi]
    rfl)
  have hbad := congrArg Prod.snd he
  norm_num at hbad

end MathlibExtTest.Analysis.Numerical.CiarletFiniteElement
