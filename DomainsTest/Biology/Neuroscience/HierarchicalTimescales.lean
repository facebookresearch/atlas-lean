/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.HierarchicalTimescales
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of local excitatory–inhibitory scale separation

A two-area family has distinct diagonal coefficients and nonzero cross-coupling for positive
`ε`. The theorem supplies both eigenvalue pools, their asymptotic orders, and exact similarity.

Sources: S. Li and X.-J. Wang, "Hierarchical timescales in the neocortex: Mathematical
mechanism and biological insights", Proc. Natl. Acad. Sci. USA 119 (2022), e2110274119,
Eqs. 1–5 and Proposition 1. https://doi.org/10.1073/pnas.2110274119
-/

namespace DomainsTest.Biology.HierarchicalTimescales

open Filter Topology Asymptotics WantedExt.Biology.HierarchicalTimescalesWanted

/-- The scale-separation theorem applies to two disconnected areas with local
excitatory–inhibitory coupling. -/
public theorem two_area_separation :
    let dEE : ℝ → Fin 2 → ℝ := fun ε i => (i.val + 1 : ℝ) * ε
    let dEI : ℝ → Fin 2 → ℝ := fun ε i => (i.val + 2 : ℝ) * ε
    let dIE : ℝ → Fin 2 → ℝ := fun _ i => (i.val + 1 : ℝ)
    let dII : ℝ → Fin 2 → ℝ := fun _ i => -(i.val + 1 : ℝ)
    ∃ A B U L : ℝ → Fin 2 → ℝ,
    (∀ i, (fun ε => A ε i + dEI ε i / dII ε i)
      =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2) ∧
    (∀ i, (fun ε => B ε i - dIE ε i / dII ε i)
      =O[𝓝[>] (0 : ℝ)] fun ε => ε) ∧
    (∀ i, (fun ε => U ε i - (dEE ε i - dEI ε i * dIE ε i / dII ε i))
      =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2) ∧
    (∀ i, (fun ε => L ε i - (dII ε i + dEI ε i * dIE ε i / dII ε i))
      =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2) ∧
    (∀ i, (fun ε => U ε i) =O[𝓝[>] (0 : ℝ)] fun ε => ε) ∧
    (∀ i, (fun ε => L ε i) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ)) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsUnit (simMatrix 2 (A ε) (B ε)).det ∧
      localMatrix 2 (dEE ε) (dEI ε) (dIE ε) (dII ε) =
        simMatrix 2 (A ε) (B ε) * sepMatrix 2 (U ε) (L ε) *
          (simMatrix 2 (A ε) (B ε))⁻¹ ∧
      (∀ i, Module.End.HasEigenvalue
        (Matrix.mulVecLin (localMatrix 2 (dEE ε) (dEI ε) (dIE ε) (dII ε))) (U ε i)) ∧
      (∀ i, Module.End.HasEigenvalue
        (Matrix.mulVecLin (localMatrix 2 (dEE ε) (dEI ε) (dIE ε) (dII ε))) (L ε i)) := by
  dsimp only
  apply eigenvalue_scale_separation (by norm_num)
    (fun ε i => (i.val + 1 : ℝ) * ε) (fun ε i => (i.val + 2 : ℝ) * ε)
    (fun _ i => (i.val + 1 : ℝ)) (fun _ i => -(i.val + 1 : ℝ))
  · refine ⟨1, 2, by norm_num, Eventually.of_forall ?_⟩
    intro ε i
    fin_cases i <;> norm_num
  · refine ⟨1, 2, by norm_num, Eventually.of_forall ?_⟩
    intro ε i
    fin_cases i <;> norm_num
  · intro i
    exact (isBigO_refl (fun ε : ℝ => ε) _).const_mul_left (i.val + 1 : ℝ)
  · intro i
    exact (isBigO_refl (fun ε : ℝ => ε) _).const_mul_left (i.val + 2 : ℝ)

end DomainsTest.Biology.HierarchicalTimescales
