/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-! # Minimum weighted edge removal as a phasing cost

For a finite SNP–fragment matrix whose compass edges all have nonzero weight, removing
edges of total absolute weight at most `K` to eliminate conflicting cycles is equivalent
to finding a phasing whose disagreeing edges have total absolute weight at most `K`.
The characterization is derived here from the compass graph's cycle–phasing equivalence.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

open Finset SimpleGraph

variable {F S : Type*} [Fintype F]

/-- A phasing agrees with an unordered SNP pair when its two alleles have the
majority-rule phasing of that pair. This condition also makes sense off the compass graph. -/
noncomputable def EdgeAgrees (M : F → S → Option Bool) (h : S → Bool) : Sym2 S → Prop :=
  Sym2.lift ⟨fun u v => majorityPhase M u v = some (h u == h v), fun u v => by
    have hw : majorityPhase M u v = majorityPhase M v u := by
      simp only [majorityPhase, weight_comm M u v]
    dsimp only
    rw [hw]
    cases h u <;> cases h v <;> rfl⟩

@[simp] theorem edgeAgrees_mk (M : F → S → Option Bool) (h : S → Bool) (u v : S) :
    EdgeAgrees M h s(u, v) ↔ majorityPhase M u v = some (h u == h v) := Iff.rfl

variable [Fintype S]

/-- The compass edges whose majority-rule phasing disagrees with `h`. -/
noncomputable def mwerBadEdges (M : F → S → Option Bool) (h : S → Bool) : Finset (Sym2 S) :=
  open Classical in (compassGraph M).edgeFinset.filter fun e => ¬ EdgeAgrees M h e

/-- The total absolute compass weight of the edges that disagree with a phasing. -/
noncomputable def mwerPhasingCost (M : F → S → Option Bool) (h : S → Bool) : ℤ :=
  ∑ e ∈ mwerBadEdges M h, |edgeWeight M e|

/-- **Minimum weighted edge removal as a phasing cost.** For finite fragments and SNPs,
assume every compass edge of `M` has nonzero weight. A set of compass edges of total absolute
weight at most `K` can be removed to leave no conflicting cycle if and only if there is a
phasing whose disagreeing compass edges have total absolute weight at most `K`.

This is derived here from the cycle–phasing characterization of compass subgraphs. -/
theorem isMWERFeasible_iff_exists_phasingCost (M : F → S → Option Bool)
    (hM : ∀ ⦃u v : S⦄, (compassGraph M).Adj u v → weight M u v ≠ 0) (K : ℕ) :
    IsMWERFeasible M K ↔ ∃ h : S → Bool, mwerPhasingCost M h ≤ K := by
  classical
  constructor
  · rintro ⟨R, hR, hcost, hcycles⟩
    have hnz : ∀ ⦃u v : S⦄, ((compassGraph M).deleteEdges ↑R).Adj u v →
        weight M u v ≠ 0 := by
      intro u v huv
      exact hM (deleteEdges_adj.mp huv).1
    obtain ⟨h, hh⟩ := (forall_not_isConflicting_iff_exists_phasing M hnz).mp hcycles
    have hsub : mwerBadEdges M h ⊆ R := by
      intro e
      refine Sym2.ind (fun u v => ?_) e
      intro he
      obtain ⟨heG, hebad⟩ := mem_filter.mp he
      have huv : (compassGraph M).Adj u v := by simpa using heG
      by_contra heR
      have hkeep : ((compassGraph M).deleteEdges ↑R).Adj u v :=
        deleteEdges_adj.mpr ⟨huv, heR⟩
      exact hebad (hh hkeep)
    refine ⟨h, ?_⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans hcost
  · rintro ⟨h, hcost⟩
    refine ⟨mwerBadEdges M h, ?_, hcost, ?_⟩
    · intro e he
      exact mem_edgeFinset.mp (mem_filter.mp he).1
    · have hnz : ∀ ⦃u v : S⦄,
          ((compassGraph M).deleteEdges ↑(mwerBadEdges M h)).Adj u v → weight M u v ≠ 0 := by
        intro u v huv
        exact hM (deleteEdges_adj.mp huv).1
      refine (forall_not_isConflicting_iff_exists_phasing M hnz).mpr ⟨h, ?_⟩
      intro u v huv
      obtain ⟨huvG, hekeep⟩ := deleteEdges_adj.mp huv
      by_contra hbad
      apply hekeep
      exact mem_filter.mpr ⟨by simpa using huvG, hbad⟩

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
