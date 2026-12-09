/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.MarkovBlanketUniqueness

/-!
# Consequences of Markov blanket uniqueness

`DomainsTest.Biology.StatisticalGenetics.MarkovBlanketUniqueness.coparent_required` checks that
minimal blankets retain co-parents.
`DomainsTest.Biology.StatisticalGenetics.MarkovBlanketUniqueness.same_blanket_law` checks that
changing variables outside the blanket preserves the conditional disease law.
`DomainsTest.Biology.StatisticalGenetics.MarkovBlanketUniqueness.collider_requires_coparent` checks
that a marginally independent co-parent cannot be removed from the faithful binary collider's
blanket.
-/

namespace DomainsTest.Biology.StatisticalGenetics.MarkovBlanketUniqueness

open Cslib.MachineLearning.GraphicalModels MetaMathlibExt.FiniteWeight
open WantedExt.Biology.MarkovBlanketUniquenessWanted

private theorem coparent_required {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T X c : Fin n) (hf : b.Faithful b.joint)
    (hXT : X ≠ T) (hTc : b.Edge T c) (hXc : b.Edge X c)
    (M : Finset (Fin n)) (hM : IsMarkovBlanket b.joint T M) : X ∈ M := by
  rw [((markovBlanket_unique n b T hf).1 M).mp hM]
  exact b.mem_markovBlanket.mpr ⟨hXT, Or.inr (Or.inr ⟨c, hTc, hXc⟩)⟩

private theorem same_blanket_law {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T : Fin n) (hf : b.Faithful b.joint)
    (x y : Fin n → α) (hxy : ∀ i ∈ insert T (b.markovBlanket T), x i = y i)
    (hx : marginal b.joint ↑(Finset.univ.erase T) x ≠ 0)
    (hy : marginal b.joint ↑(Finset.univ.erase T) y ≠ 0) :
    b.joint x / marginal b.joint ↑(Finset.univ.erase T) x =
      b.joint y / marginal b.joint ↑(Finset.univ.erase T) y := by
  have h := (markovBlanket_unique n b T hf).2.1
  rw [h x hx, h y hy, marginal_congr_of_eqOn b.joint _ hxy,
    marginal_congr_of_eqOn b.joint _ (fun i hi => hxy i (Finset.mem_insert_of_mem hi))]

private theorem collider_requires_coparent {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (b : BayesNet α n) (T : Fin n) (hf : b.Faithful b.joint) :
    ∃ c : BayesNet Bool 3, c.Faithful c.joint ∧ CondIndep c.joint {0} {1} ∅ ∧
      ¬ IsMarkovBlanket c.joint 0 {(2 : Fin 3)} := by
  obtain ⟨c, hc, _, _, h1, hindep⟩ := (markovBlanket_unique n b T hf).2.2
  refine ⟨c, hc, hindep, ?_⟩
  intro hM
  have heq := ((markovBlanket_unique 3 c 0 hc).1 {(2 : Fin 3)}).mp hM
  rw [← heq] at h1
  simp at h1

end DomainsTest.Biology.StatisticalGenetics.MarkovBlanketUniqueness
