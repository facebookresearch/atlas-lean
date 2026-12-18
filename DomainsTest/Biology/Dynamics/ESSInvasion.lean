/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ESSInvasion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for evolutionarily stable strategies refining symmetric Nash equilibria

* In the neutral game `!![1, 1; 1, 1]`, the barycenter `(1/2, 1/2)` is not evolutionarily
  stable: the pure strategy `(1, 0)` earns as much as it at every share, so the invasion
  inequality fails.
* In the Hawk–Dove game `!![-1, 2; 0, 1]`, the barycenter is evolutionarily stable. So it resists
  invasion by `(1, 0)`, it is a Nash equilibrium of the bimatrix game `(A, Aᵀ)` against itself,
  and `(1, 0)`, a best response to it, earns less against itself than the barycenter earns
  against it.
-/

open Matrix Convexity MathlibExt.Biology.Dynamics.Replicator MathlibExt.GameTheory.LemkeHowsonWanted
  Domains.Biology.Dynamics.ESSInvasion

namespace MathlibExtTest.Biology.Dynamics.ESSInvasion

/-- The barycenter `(1/2, 1/2)`. -/
noncomputable def half : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

/-- The pure strategy `(1, 0)`. -/
noncomputable def pure0 : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1, 0] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

theorem half_weights : ⇑half.weights = ![1 / 2, 1 / 2] :=
  funext fun i => StdSimplex.ofWeights_weights _ _ _ i

theorem pure0_weights : ⇑pure0.weights = ![1, 0] :=
  funext fun i => StdSimplex.ofWeights_weights _ _ _ i

theorem pure0_ne_half : pure0 ≠ half := fun h => by
  have := congrFun (congrArg (fun s : StdSimplex ℝ (Fin 2) => ⇑s.weights) h) 0
  simp only [pure0_weights, half_weights] at this
  norm_num at this

theorem sum_weights_two (t : StdSimplex ℝ (Fin 2)) : t.weights 0 + t.weights 1 = 1 := by
  have := t.total
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this

/-- The neutral game: every strategy earns `1` against everything. -/
def neutral : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

example : ¬IsESS neutral ⇑half.weights := by
  rw [← (forall_invasion_iff_isESS neutral half).1]
  intro h
  obtain ⟨εt, hεt, hε⟩ := h pure0 pure0_ne_half
  have := hε (εt / 2) ⟨by linarith, by linarith⟩
  simp only [half_weights, pure0_weights, neutral, dotProduct, mulVec, Fin.sum_univ_two] at this
  norm_num at this

/-- The Hawk–Dove game with value `2` and cost `4`. -/
def hawkDove : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 2; 0, 1]

theorem hawkDove_mulVec_half : hawkDove *ᵥ ⇑half.weights = ![1 / 2, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [hawkDove, half_weights, mulVec, dotProduct, Fin.sum_univ_two]

theorem half_isESS_hawkDove : IsESS hawkDove ⇑half.weights := by
  refine ⟨⟨fun i => half.nonneg i, by
    rw [half_weights]
    norm_num [Fin.sum_univ_two]⟩, fun q hq hne => Or.inr ⟨?_, ?_⟩⟩
  · have h1 := hq.2
    simp only [Fin.sum_univ_two] at h1
    rw [hawkDove_mulVec_half]
    simp only [half_weights, dotProduct, Fin.sum_univ_two]
    norm_num
    linarith
  · have h1 := hq.2
    simp only [Fin.sum_univ_two] at h1
    have h0 : q 0 - 1 / 2 ≠ 0 := fun h0 => hne <| by
      rw [half_weights]
      funext i
      fin_cases i <;> simp <;> linarith
    have hsq := pow_pos (abs_pos.2 h0) 2
    rw [sq_abs] at hsq
    simp only [half_weights, hawkDove, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
    nlinarith

example : ∃ εt : ℝ, 0 < εt ∧ ∀ ε ∈ Set.Ioo 0 εt,
    (1 - ε) * (⇑pure0.weights ⬝ᵥ hawkDove *ᵥ ⇑half.weights) +
        ε * (⇑pure0.weights ⬝ᵥ hawkDove *ᵥ ⇑pure0.weights) <
      (1 - ε) * (⇑half.weights ⬝ᵥ hawkDove *ᵥ ⇑half.weights) +
        ε * (⇑half.weights ⬝ᵥ hawkDove *ᵥ ⇑pure0.weights) :=
  (forall_invasion_iff_isESS hawkDove half).1.mpr half_isESS_hawkDove pure0 pure0_ne_half

example : IsSymmetricBimatrixNash hawkDove half :=
  ((forall_invasion_iff_isESS hawkDove half).2 half_isESS_hawkDove).2.1

example : ⇑pure0.weights ⬝ᵥ hawkDove *ᵥ ⇑pure0.weights <
    ⇑half.weights ⬝ᵥ hawkDove *ᵥ ⇑pure0.weights := by
  refine ((forall_invasion_iff_isESS hawkDove half).2 half_isESS_hawkDove).2.2 pure0
    pure0_ne_half fun t' => ?_
  have h1 := sum_weights_two t'
  rw [hawkDove_mulVec_half]
  simp only [pure0_weights, dotProduct, Fin.sum_univ_two]
  norm_num
  linarith

end MathlibExtTest.Biology.Dynamics.ESSInvasion
