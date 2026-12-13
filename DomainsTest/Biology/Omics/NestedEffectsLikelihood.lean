/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.NestedEffectsLikelihood
import Mathlib.Tactic.NormNum

/-!
# Tests for the nested effects model likelihood

Instantiates the main statement on three signaling genes and one E-gene, with every p-value `1/4`,
`π = 0`, `β = 3`, uniform attachment weights `1/3`, edge beliefs equal to the edges of the chain
`0 → 1 → 2` and `lam = 1`, so that every hypothesis holds, and reads off a closed maximum-likelihood
network, the idempotence of the closure and the chain example.

## References

* H. Fröhlich, M. Fellmann, H. Sültmann, A. Poustka, T. Beißbarth, "Large scale statistical
  inference of signaling pathways from RNAi and microarray data", BMC Bioinformatics 8 (2007), 386,
  https://doi.org/10.1186/1471-2105-8-386.
-/

namespace DomainsTest.Biology.Omics.NestedEffectsLikelihood

open WantedExt.Biology.NestedEffectsLikelihoodWanted

private noncomputable def uniform : AttachmentPrior 3 1 := fun _ _ _ => 1 / 3

private def belief (a b : Fin 3) : ℝ := edgeValue (chain a b)

/-- Uniform attachment weights give a transitively closed network of maximal likelihood, and the
closure is idempotent; all hypotheses of the main statement hold on the three-gene example. -/
example : (∃ Φ : Network 3, closure Φ = Φ ∧ ∀ Ψ,
      likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3) uniform Ψ ≤
        likelihood (fun _ _ => (1 : ℝ) / 4) (fun _ => 0) (fun _ => 3) uniform Φ) ∧
    closure (closure chain) = closure chain ∧ RawGraphCounterexample := by
  have h := marginalLikelihood_regularization_closure 3 1 (by norm_num)
    (fun _ _ => 1 / 4) (fun _ _ => ⟨by norm_num, by norm_num⟩) (fun _ => 0) (fun _ => 3)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => by norm_num) uniform
    (fun _ _ _ => by norm_num [uniform]) (fun _ _ => by simp [uniform])
    belief (fun a b => by unfold belief edgeValue; split_ifs <;> norm_num) 1 zero_le_one
  obtain ⟨-, -, -, -, -, hidem, hinv, ⟨hunif, -⟩, -, hraw⟩ := h
  exact ⟨(hinv hunif).2.2, hidem chain, hraw⟩

end DomainsTest.Biology.Omics.NestedEffectsLikelihood
