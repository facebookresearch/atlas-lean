/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Antichain
public import MathlibExt.InformationTheory.ConditionalEntropy
public import Domains.Biology.Neuroscience.DoubleRedundancy

/-!
# Double-redundancy lattice and the fifteen-for-free property

The four PID antichains and their product index the integrated information decomposition.
-/

@[expose] public section

namespace WantedExt.Biology.DoubleRedundancyWanted

open Finset MeasureTheory

/-- The Williams–Beer relation on source families: $\alpha \le \beta$ iff every member of $\beta$
contains some member of $\alpha$, that is, for every $b \in \beta$ there is $a \in \alpha$ with
$a \subseteq b$. On antichains it is the Williams–Beer partial order; on arbitrary families it is
only a preorder. -/
def FamilyLE (α β : SourceFamily) : Prop :=
  ∀ b ∈ β, ∃ a ∈ α, a ⊆ b

/-- The encoding enumerates exactly the nonempty antichains of nonempty component subsets. -/
lemma antichain_range : ∀ α : SourceFamily,
    (IsSourceFamily α ∧ IsAntichain (· ⊆ ·) (α : Set ComponentSet)) ↔
      ∃! s : PIDNode, antichain s = α := by
  unfold IsSourceFamily IsAntichain Set.Pairwise ExistsUnique antichain
  simp only [Pi.compl_apply, compl_iff_not, Finset.mem_coe]
  decide

/-- Inclusion on the encoding is exactly the Williams–Beer order. -/
lemma antichain_le : ∀ s t : PIDNode,
    FamilyLE (antichain s) (antichain t) ↔ s ≤ t := by
  unfold FamilyLE antichain
  decide

/-- The product lattice has sixteen nodes. -/
lemma card_doubleNode : Fintype.card DoubleNode = 16 := by
  decide

end WantedExt.Biology.DoubleRedundancyWanted
