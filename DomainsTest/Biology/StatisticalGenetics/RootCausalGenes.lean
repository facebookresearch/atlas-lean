/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.RootCausalGenes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Tests for root causal genes in structural causal models

The model `X₀ = E₀`, `X₁ = X₀ xor E₁` on `Bool`, with fair coins as the laws of the error terms.

* `E₀` is a root cause of `X₁`, and `E₁` is not a root cause of `X₀`, so `E₁` and `X₀` are
  independent.
* Conditioning `X₁ = true` on `E₁ = true` and `X₀ = false`, an event of positive probability, is
  conditioning it on `X₁ = true` and `X₀ = false`.
-/

public section

namespace DomainsTest.Biology.StatisticalGenetics.RootCausalGenes

open Domains.Biology.StatisticalGenetics.RootCausalGenes Cslib.MachineLearning.GraphicalModels
open Convexity

-- The fair coin on `Bool`.
@[nolint docBlame]
noncomputable def fair : StdSimplex ℝ Bool :=
  StdSimplex.duple (s := 1 / 2) (t := 1 / 2) true false (by norm_num) (by norm_num) (by norm_num)

-- The parents: `X₀ → X₁`.
@[nolint docBlame]
def xorPa : (k : Fin 2) → Finset (Fin k)
  | ⟨0, _⟩ => ∅
  | ⟨1, _⟩ => {0}
  | ⟨_ + 2, h⟩ => absurd h (by omega)

-- The structural equations `X₀ = E₀` and `X₁ = X₀ xor E₁`.
@[nolint docBlame]
def xorMech : (k : Fin 2) → (xorPa k → Bool) → Bool → Bool
  | ⟨0, _⟩ => fun _ e => e
  | ⟨1, _⟩ => fun z e => xor (z ⟨0, by simp [xorPa]⟩) e
  | ⟨_ + 2, h⟩ => absurd h (by omega)

-- The model.
@[nolint docBlame]
noncomputable def xorSCM : SCM Bool Bool 2 where
  pa := xorPa
  noise _ := fair
  mech := xorMech

/-- In the model with $X_0 = E_0$ and $X_1 = X_0 \oplus E_1$ on $\{0, 1\}$, the error term $E_0$ is
a root cause of $X_1$, the error term $E_1$ is not a root cause of $X_0$, and $E_1$ and $X_0$ are
independent. -/
theorem xor_rootCauses :
    IsRootCause xorSCM 0 1 ∧ ¬IsRootCause xorSCM 1 0 ∧
      ∀ b y, prob xorSCM (fun u => u 1 = b ∧ xorSCM.solve u 0 = y) =
        prob xorSCM (fun u => u 1 = b) * prob xorSCM (fun u => xorSCM.solve u 0 = y) := by
  have h10 : ¬IsRootCause xorSCM 1 0 := fun h => absurd h.le (by decide)
  refine ⟨Relation.ReflTransGen.single ⟨⟨0, by omega⟩, by simp [xorSCM, xorPa], rfl⟩, h10, ?_⟩
  by_contra h
  exact h10 (isRootCause_of_dependent xorSCM 1 0 (Or.inl h))

/-- In the same model, the event $E_1 = 1$, $X_0 = 0$ has positive probability, and conditioning
$X_1 = 1$ on it is conditioning on $X_1 = 1$, $X_0 = 0$. -/
theorem xor_condProb :
    condProb xorSCM (fun u => xorSCM.solve u 1 = true)
        (fun u => u 1 = true ∧ xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) =
      condProb xorSCM (fun u => xorSCM.solve u 1 = true)
        (fun u => xorSCM.solve u 1 = xorSCM.mech 1 (fun _ => false) true ∧
          xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) := by
  have hu : xorSCM.solve ![false, true] = ![false, true] := by
    rw [SCM.solve_eq_iff]
    intro k
    fin_cases k <;> rfl
  have hA : (![false, true] : Fin 2 → Bool) 1 = true ∧
      xorSCM.paVal 1 (xorSCM.solve ![false, true]) = fun _ => false := by
    refine ⟨rfl, ?_⟩
    funext q
    obtain ⟨q, hq⟩ := q
    have hq0 : q = ⟨0, by omega⟩ := by simpa [xorSCM, xorPa] using hq
    subst hq0
    simp only [SCM.paVal, hu]
    rfl
  have hpos : 0 < prob xorSCM
      (fun u => u 1 = true ∧ xorSCM.paVal 1 (xorSCM.solve u) = fun _ => false) := by
    unfold prob exOn ex
    refine Finset.sum_pos' (fun u _ => mul_nonneg (Finset.prod_nonneg fun k _ =>
      (xorSCM.noise k).weights_nonneg _) (by dsimp only; split_ifs <;> norm_num))
      ⟨![false, true], Finset.mem_univ _, ?_⟩
    dsimp only
    simp only [hA, and_self, ↓reduceIte]
    simp [xorSCM, fair]
  exact (condProb_errorTerm_eq xorSCM 1 1 true true (fun _ => false) hpos).2

end DomainsTest.Biology.StatisticalGenetics.RootCausalGenes
