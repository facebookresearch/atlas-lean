/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CombinationTherapyResistance

/-!
# Eradication of a lesion under combination therapy

In the multitype birth–death model of Bozic, Reiter, Allen, Antal, Chatterjee, Shah et al.
(`Domains.Biology.CancerGenomics.CombinationTherapyResistance`), a lesion grows from one fully
sensitive cell until it contains `M` cells, and is then treated: every type other than the
fully resistant type `univ` divides at rate `b'` and dies at rate `d' > b'`, while type `univ`
keeps the rates `b, d`. This file states that, for parameters satisfying `Params.IsValid`
(`0 < u`, `0 < d < b`, `0 < b' < d'`, `0 < M` and `u * ∑_{A ≠ ∅} n A ≤ 1`), the lesion is
eradicated almost surely exactly when the fully resistant population eventually vanishes for
good, along the jump chain of the model.

## References

* I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
  dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
  Materials and methods ("Model") and Results. <https://doi.org/10.7554/eLife.00747>,
  PMCID PMC3691570.
-/

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.CombinationTherapyResistance

namespace WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted

/-- **Eradication happens exactly when no fully resistant cell remains.** Let `p` be parameters
satisfying `Params.IsValid`: `0 < u`, `0 < d < b`, `0 < b' < d'`, `0 < M`, and
`u * ∑_{A ≠ ∅} n A ≤ 1`. Then, almost surely under `inputLaw p`, the jump chain started from
`initial p.M` reaches the empty lesion at some step if and only if, from some step on, it has no
cell of type `univ`.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary
dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747,
Results, text after Equation (1) ("The therapy is successful if there is no resistant lineage
arising"), with the model of Materials and methods, "Model". -/
public theorem_wanted ae_eradicated_iff {k : ℕ} (p : Params k) (hp : p.IsValid) :
    ∀ᵐ ω ∂inputLaw p,
      (∃ n, total (ctmcJumpChain (initial p.M) ω n) = 0) ↔
        ∃ n, ∀ m ≥ n, (ctmcJumpChain (initial p.M) ω m).1 univ = 0

end WantedExt.Biology.CancerGenomics.CombinationTherapyResistanceWanted
