/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Logics.FirstOrder.MetricExistsForall

/-!
# Undecidability of existential-universal validity in metric spaces

The inclusion hypothesis concerns the integer line with its actual metric, not merely the
cardinality of a member of the class. The order of the blocks is essential: validity in all
metric spaces for the opposite, universal-existential fragment is decidable.
-/

public section

namespace Cslib.Logic.MetricExistsForall

/-- For every class of metric spaces containing the integer line, its valid existential-universal
sentences form an undecidable set. R. Solovay, R. Arthan and J. Harrison, *Some new results on
decidability for elementary algebra and geometry*, arXiv:0904.3482v3, Theorem 9, p. 34. -/
public theorem_wanted not_tm2Decidable_validCodes_of_integerLine_mem :
  ∀ (K : Set Space), integerLine ∈ K → ¬ Cslib.Decidability.TM2Decidable (· ∈ ValidCodes K)

end Cslib.Logic.MetricExistsForall
