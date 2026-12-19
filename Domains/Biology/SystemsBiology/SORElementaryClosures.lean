/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ChemicalOrganizationCycles
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Closure
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Organizational reaction sets and elementary reaction closures

A nondepleting flux can be distributed among distinct closed compartments precisely when its
positive support is a union of elementary reaction closures and includes all inflows. We use
compartment-wise feasibility, not feasibility for the union of the species sets. The inflow
constraint matters when the support is empty.

Sources: S. Peter, L. Woitke, P. Dittrich and B. Ibrahim, *Computing all persistent subspaces
of a reaction-diffusion system*, Scientific Reports 13 (2023), 17169, Definitions 1–6, Lemma 3
and equation (29), https://doi.org/10.1038/s41598-023-44244-x.
-/

@[expose] public section

namespace Biology.OrganizationalReactions

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.ChemicalOrganizationCyclesWanted
open scoped NNReal

variable {S ρ : Type*} [Fintype S] [Fintype ρ] [DecidableEq S]

private theorem mem_on {N : ReactionNetwork S ρ} {r : ρ} {A : Finset S} :
    r ∈ ReactionsOn N A ↔ Support N r ⊆ A := by
  simp [ReactionsOn]

/-- In a network on finite species and reactions, the closure of a species set is the least
closed superset: it contains precisely the species lying in every closed superset. Here
closed means containing every product of every reaction whose reactants are present. Species
equality is decidable.

Sources: Peter, Woitke, Dittrich and Ibrahim (2023), Definitions 1 and 3,
https://doi.org/10.1038/s41598-023-44244-x. -/
noncomputable def speciesClosure (N : ReactionNetwork S ρ) : ClosureOperator (Finset S) := by
  classical
  let cl (A : Finset S) := Finset.univ.filter fun x =>
    ∀ B : Finset S, A ⊆ B → IsClosed N B → x ∈ B
  have mem (A : Finset S) (x : S) : x ∈ cl A ↔ ∀ B, A ⊆ B → IsClosed N B → x ∈ B := by
    simp [cl]
  refine ClosureOperator.ofPred cl (IsClosed N) ?_ ?_ ?_
  · intro A x hx
    exact (mem A x).2 fun _ hAB _ => hAB hx
  · intro A r hr x hx
    apply (mem A x).2
    intro B hAB hB
    have hsub : cl A ⊆ B := fun y hy => (mem A y).1 hy B hAB hB
    have hr' : Support N r ⊆ cl A := (Finset.mem_filter.1 hr).2
    exact hB r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr'.trans hsub⟩) hx
  · intro A B hAB hB x hx
    exact (mem A x).1 hx B hAB hB

/-- In a finite network with decidable species equality, the elementary reaction closure of `r`
consists of all reactions whose reactants lie in the species closure of the reactants of `r`.

Sources: Peter, Woitke, Dittrich and Ibrahim (2023), Definition 5, equation (11),
https://doi.org/10.1038/s41598-023-44244-x. -/
noncomputable def elementaryReactionClosure (N : ReactionNetwork S ρ) (r : ρ) : Finset ρ :=
  ReactionsOn N (speciesClosure N (Support N r))

/-- For a network with finitely many reactions and a nonnegative real rate for each reaction,
net production is nonnegative at each species: `∑ᵣ (prodᵣₛ − srcᵣₛ) vᵣ ≥ 0` for every `s`.

Sources: Peter, Woitke, Dittrich and Ibrahim (2023), equation (8),
https://doi.org/10.1038/s41598-023-44244-x. -/
def Nondepleting (N : ReactionNetwork S ρ) (v : ρ → ℝ≥0) : Prop :=
  ∀ s, 0 ≤ ∑ r, ((N.prod r s : ℝ) - N.src r s) * (v r : ℝ)

/-- In a finite network with decidable species equality, `R` is the positive support of a
nondepleting total flux obtained by summing nonnegative local fluxes on a **nonempty** finite
set of distinct closed compartments.
A local flux is positive exactly on the reactions its compartment supports. The distributed
species set is the union of the compartments; the total flux need not be feasible for that union.

Sources: Peter, Woitke, Dittrich and Ibrahim (2023), Definitions 2, 4 and 6, equations
(7)–(9) and (12)–(15); feasibility here is compartment-wise as in (9) and (15),
https://doi.org/10.1038/s41598-023-44244-x. -/
def IsOrganizationalReactionSet (N : ReactionNetwork S ρ) (R : Finset ρ) : Prop :=
  ∃ v : ρ → ℝ≥0, Nondepleting N v ∧ (∀ r, r ∈ R ↔ 0 < v r) ∧
    ∃ (C : Finset (Finset S)) (w : Finset S → ρ → ℝ≥0), C.Nonempty ∧
      (∀ A ∈ C, IsClosed N A) ∧ (∀ A ∈ C, ∀ r, 0 < w A r ↔ r ∈ ReactionsOn N A) ∧
      ∀ r, ∑ A ∈ C, w A r = v r

private theorem mem_own_erc (N : ReactionNetwork S ρ) (r : ρ) :
    r ∈ elementaryReactionClosure N r := mem_on.2 ((speciesClosure N).le_closure _)

private theorem split_rates (N : ReactionNetwork S ρ) (v : ρ → ℝ≥0) (C : Finset (Finset S))
    (hcover : ∀ r, 0 < v r ↔ ∃ A ∈ C, r ∈ ReactionsOn N A) :
    ∃ w : Finset S → ρ → ℝ≥0, (∀ A ∈ C, ∀ r, 0 < w A r ↔ r ∈ ReactionsOn N A) ∧
      ∀ r, ∑ A ∈ C, w A r = v r := by
  classical
  let carriers (r : ρ) := C.filter fun A => r ∈ ReactionsOn N A
  have hpos (r : ρ) : 0 < v r ↔ (carriers r).Nonempty := by
    simp [carriers, Finset.Nonempty, hcover]
  let w (A : Finset S) (r : ρ) :=
    if r ∈ ReactionsOn N A then v r / ((carriers r).card : ℝ≥0) else 0
  refine ⟨w, ?_, ?_⟩
  · intro A hA r
    by_cases hr : r ∈ ReactionsOn N A
    · have hv := (hcover r).2 ⟨A, hA, hr⟩
      have hn : 0 < ((carriers r).card : ℝ≥0) := Nat.cast_pos.mpr ((hpos r).1 hv).card_pos
      simp [w, hr, div_pos hv hn]
    · simp [w, hr]
  · intro r
    change (∑ A ∈ C, if r ∈ ReactionsOn N A then v r / ((carriers r).card : ℝ≥0) else 0) = _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change ((carriers r).card : ℝ≥0) * (v r / ((carriers r).card : ℝ≥0)) = v r
    by_cases hv : 0 < v r
    · have hn : 0 < ((carriers r).card : ℝ≥0) := Nat.cast_pos.mpr ((hpos r).1 hv).card_pos
      rw [mul_comm, div_mul_cancel₀ _ hn.ne']
    · have hz : v r = 0 := le_antisymm (le_of_not_gt hv) zero_le
      simp [hz]

variable [DecidableEq ρ]

private theorem exists_closed_cover (N : ReactionNetwork S ρ) (R : Finset ρ)
    (hERC : R = R.biUnion (elementaryReactionClosure N))
    (hin : ∀ r, Support N r = ∅ → r ∈ R) :
    ∃ C : Finset (Finset S), C.Nonempty ∧ (∀ A ∈ C, IsClosed N A) ∧
      ∀ r, r ∈ R ↔ ∃ A ∈ C, r ∈ ReactionsOn N A := by
  classical
  by_cases hR : R.Nonempty
  · let B (r : ρ) := speciesClosure N (Support N r)
    refine ⟨R.image B, hR.image _, ?_, ?_⟩
    · intro A hA
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hA
      exact (speciesClosure N).isClosed_closure _
    · intro r
      constructor
      · intro hr
        exact ⟨B r, Finset.mem_image_of_mem _ hr, mem_own_erc N r⟩
      · rintro ⟨A, hA, hr⟩
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hA
        exact hERC.symm ▸ (Finset.mem_biUnion.2 ⟨q, hq, hr⟩ : r ∈ R.biUnion _)
  · have hempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.1 hR
    subst R
    have hnone (r : ρ) : r ∉ ReactionsOn N ∅ := by
      intro hr
      exact Finset.notMem_empty r (hin r (Finset.subset_empty.1 (mem_on.1 hr)))
    refine ⟨{∅}, Finset.singleton_nonempty _, ?_, ?_⟩
    · simpa only [Finset.mem_singleton, forall_eq] using
        (show IsClosed N ∅ from fun r hr => (hnone r hr).elim)
    · intro r
      simp [hnone r]

/-- **SOR characterization by elementary reaction closures, with inflows.** For a finite
reaction network with decidable species and reaction equality and a set `R` of reactions,
`R` is organizational in the compartment-wise sense iff some nonnegative flux has nonnegative
net production and is positive exactly on `R`,
`R` equals the union of the elementary reaction closures of its members, and `R` contains every
reaction with empty reactant support. This is the support criterion, not an equivalence with a
fixed numerical upper bound on flux. The inflow condition also applies to the empty set.

Sources: Peter, Woitke, Dittrich and Ibrahim (2023), Definitions 2, 4–6 and Lemma 3, with the
full-support and inflow constraints explicit in equation (29); this equivalence is proved here,
https://doi.org/10.1038/s41598-023-44244-x. -/
theorem isOrganizationalReactionSet_iff (N : ReactionNetwork S ρ) (R : Finset ρ) :
    IsOrganizationalReactionSet N R ↔ ∃ v : ρ → ℝ≥0, Nondepleting N v ∧
      (∀ r, r ∈ R ↔ 0 < v r) ∧ R = R.biUnion (elementaryReactionClosure N) ∧
      ∀ r, Support N r = ∅ → r ∈ R := by
  classical
  constructor
  · rintro ⟨v, hv, hs, C, w, hC, hc, hw, hsum⟩
    have hcovered (r : ρ) : r ∈ R ↔ ∃ A ∈ C, r ∈ ReactionsOn N A := by
      rw [hs, ← hsum, Finset.sum_pos_iff]
      exact exists_congr fun A => and_congr_right fun hA => hw A hA r
    refine ⟨v, hv, hs, le_antisymm ?_ ?_, ?_⟩
    · intro r hr
      exact Finset.mem_biUnion.2 ⟨r, hr, mem_own_erc N r⟩
    · intro q hq
      obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨A, hA, hrA⟩ := (hcovered r).1 hr
      have hle : speciesClosure N (Support N r) ≤ A :=
        ClosureOperator.closure_min (c := speciesClosure N) (mem_on.1 hrA) (hc A hA)
      exact (hcovered q).2 ⟨A, hA, mem_on.2 ((mem_on.1 hqr).trans hle)⟩
    · intro r hr
      obtain ⟨A, hA⟩ := hC
      exact (hcovered r).2 ⟨A, hA, mem_on.2 (hr ▸ Finset.empty_subset _)⟩
  · rintro ⟨v, hv, hs, hERC, hin⟩
    obtain ⟨C, hC, hc, hcover⟩ := exists_closed_cover N R hERC hin
    obtain ⟨w, hw, hsum⟩ := split_rates N v C fun r => (hs r).symm.trans (hcover r)
    exact ⟨v, hv, hs, C, w, hC, hc, hw, hsum⟩

/-- **The inflow constraint cannot be omitted.** In the one-species network whose only
reaction is `∅ → a`, zero flux is nondepleting, its positive support is empty, and the union of
the elementary closures indexed by that support is empty. Nevertheless the empty reaction set
is not organizational: the inflow is active in every compartment of a nonempty distribution.

Sources: Counterexample derived here from Peter, Woitke, Dittrich and Ibrahim (2023),
Definitions 2 and 4 and the inflow constraint in (29),
https://doi.org/10.1038/s41598-023-44244-x. -/
theorem empty_inflow_counterexample :
    let N : ReactionNetwork Unit Unit := ⟨fun _ _ => 0, fun _ _ => 1⟩
    let R : Finset Unit := ∅
    let v : Unit → ℝ≥0 := 0
    Nondepleting N v ∧ (∀ r, r ∈ R ↔ 0 < v r) ∧ R = R.biUnion (elementaryReactionClosure N) ∧
      ¬ IsOrganizationalReactionSet N R := by
  dsimp only
  refine ⟨by simp [Nondepleting], by simp, by simp, ?_⟩
  intro h
  obtain ⟨v, _, hs, C, w, ⟨A, hA⟩, _, hw, hsum⟩ := h
  refine Finset.notMem_empty () ((hs ()).2 ?_)
  rw [← hsum]
  exact Finset.sum_pos_iff.2 ⟨A, hA, (hw A hA ()).2 (mem_on.2 (by simp [Support]))⟩

end Biology.OrganizationalReactions
