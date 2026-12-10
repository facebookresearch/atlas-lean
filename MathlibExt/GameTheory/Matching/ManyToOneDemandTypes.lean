/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.CollegeAdmissions
public import MathlibExt.GameTheory.Matching.Contracts.Choice
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Many-to-one matching with preferences over sets of workers: stability and demand types

Huang's many-to-one matching market (`Market`): workers strictly rank the firms and remaining
unmatched, and firms strictly rank the sets of workers, so their preferences may exhibit
complementarities. A firm chooses its most preferred subset of the workers available to it
(`Market.choice`). A matching assigns each worker a firm or nothing; it is stable
(`Market.IsStable`) when it is individually rational and no firm and set of workers block it. A
firm's preference is substitutable (`Market.IsSubstitutable`) when a worker it chooses stays chosen
as another available worker becomes unavailable, and its demand type (`Market.demandType`) collects
the changes in its chosen set as the available set shrinks.

## Main definitions

* `Market`: workers' preferences over the firms and firms' preferences over sets of workers.
* `Market.IsStable`: individually rational matchings that no firm and set of workers block.
* `Market.IsSubstitutable`: substitutable preferences of a firm.
* `Market.demandType`: the demand type of a firm.

## Implementation notes

A matching is each worker's firm, `none` being the null firm, and the set of workers of a firm is
its roster (`roster`), so a worker is assigned to a firm exactly when she belongs to its set. A
firm's choice is the greatest subset under its strict order; it is a choice function of matching
with contracts, the workers being the contracts, that satisfies the irrelevance of rejected
contracts (`Market.irc_choiceFn`), and the substitutability here is the substitutes condition
there (`Market.isSubstitutable_iff_substitutes`). Demand types are sets of integer vectors indexed
by the workers, and the matrix with the vectors of a set as columns is `columnMatrix`, whose total
unimodularity is Mathlib's `Matrix.IsTotallyUnimodular`.

The choice from a strict order on sets (`exists_greatest`, `Market.choice`) is a stopgap: pull
request #28513 (many-to-many matching) defines the same choice, `choice`, with the same lemmas,
and once it is merged this module is to use it, keeping only the public helpers its definitions
need here.

## References

* C. Huang, *Stable matching: an integer programming approach*, Theoretical Economics 18 (2023),
  37–63, Sections 2.1–2.2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ManyToOne

open MathlibExt.Order Finset
open MathlibExt.GameTheory.Matching.CollegeAdmissions (roster mem_roster)

variable {W F : Type*}

/-- **Many-to-one matching market with preferences over sets of workers.** There are firms `F`
and workers `W`, and the null firm `∅` means remaining unmatched; write `F̃ = F ∪ {∅}`. Each worker
`w` has a strict, transitive and complete preference `≻_w` over `F̃`, and each firm `f` has one,
`≻_f`, over the finite sets of workers.

Source: C. Huang, "Stable matching: an integer programming approach", Theoretical Economics 18
(2023), 37–63 (read in the published article on the Econometric Society's website), Section 2.1,
the market `Γ = (W, F, ≻_W, ≻_F)`, with finitely many firms and workers; introduced here for any
types of firms and workers, the firms ranking the finite sets of workers. -/
structure Market (W F : Type*) where
  /-- Each worker's strict preference over the firms and remaining unmatched (`none`). -/
  workerPrefs : W → StrictTotalOrder (Option F)
  /-- Each firm's strict preference over the finite sets of workers. -/
  firmPrefs : F → StrictTotalOrder (Finset W)

/-! ### Choice -/

-- A nonempty finite set has a greatest element under a strict total order.
theorem exists_greatest {α : Type*} (p : StrictTotalOrder α) {T : Finset α} (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, y ≠ x → p.lt x y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact absurd hT (by simp)
  | insert a T ha ih =>
    rcases T.eq_empty_or_nonempty with hT' | hT'
    · subst hT'
      exact ⟨a, mem_insert_self _ _, fun y hy hya => absurd (by simpa using hy) hya⟩
    · obtain ⟨x, hx, hxy⟩ := ih hT'
      by_cases hax : p.lt a x
      · refine ⟨a, mem_insert_self _ _, fun y hy hya => ?_⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact absurd rfl hya
        · by_cases hyx : y = x
          · exact hyx ▸ hax
          · exact p.trans hax (hxy y hy hyx)
      · have hxa : x ≠ a := fun e => ha (e ▸ hx)
        have hxa' : p.lt x a := (p.total hxa).resolve_right hax
        refine ⟨x, mem_insert_of_mem hx, fun y hy hyx => ?_⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact hxa'
        · exact hxy y hy hyx

namespace Market

-- A firm's choice from a set of workers: its most preferred subset of it.
noncomputable def choice (M : Market W F) (f : F) (S : Finset W) : Finset W :=
  (exists_greatest (M.firmPrefs f) (powerset_nonempty (s := S))).choose

variable (M : Market W F)

-- The choice is a subset of the available set.
theorem choice_subset (f : F) (S : Finset W) : M.choice f S ⊆ S :=
  mem_powerset.1 (exists_greatest (M.firmPrefs f) (powerset_nonempty (s := S))).choose_spec.1

-- The firm prefers its choice to every other subset of the available set.
private theorem choice_lt {f : F} {S T : Finset W} (hT : T ⊆ S) (hne : T ≠ M.choice f S) :
    (M.firmPrefs f).lt (M.choice f S) T :=
  (exists_greatest (M.firmPrefs f) (powerset_nonempty (s := S))).choose_spec.2 T
    (mem_powerset.2 hT) hne

-- A subset of the available set that the firm prefers to every other one is its choice.
theorem choice_eq_of {f : F} {S X : Finset W} (hX : X ⊆ S)
    (hbest : ∀ T ⊆ S, T ≠ X → (M.firmPrefs f).lt X T) : M.choice f S = X := by
  by_contra hne
  exact (M.firmPrefs f).irrefl _ ((M.firmPrefs f).trans (M.choice_lt hX (Ne.symm hne))
    (hbest _ (M.choice_subset f S) hne))

-- Removing workers the firm does not choose does not change its choice.
private theorem choice_eq_choice {f : F} {S T : Finset W} (hTS : M.choice f T ⊆ S) (hST : S ⊆ T) :
    M.choice f S = M.choice f T :=
  M.choice_eq_of hTS fun _ hU hne => M.choice_lt (hU.trans hST) hne

variable [DecidableEq W]

-- A firm's choice as a choice function of matching with contracts, the workers being the
-- contracts.
noncomputable def choiceFn (f : F) : Contracts.ChoiceFn W :=
  ⟨M.choice f, M.choice_subset f⟩

-- It satisfies the irrelevance of rejected contracts.
theorem irc_choiceFn (f : F) : (M.choiceFn f).IRC :=
  fun _ _ hTS hST => M.choice_eq_choice hTS hST

/-! ### Stability -/

variable [Fintype W]

-- Individual rationality: every worker weakly prefers her firm to remaining unmatched, and every
-- firm chooses all of its workers.
def IsIndividuallyRational (μ : W → Option F) : Prop :=
  (∀ w, ¬ (M.workerPrefs w).lt none (μ w)) ∧ ∀ f, M.choice f (roster μ f) = roster μ f

-- A firm and a set of workers block a matching when each of the workers weakly prefers the firm
-- to her assignment and the firm prefers the set to its workers.
def Blocks (μ : W → Option F) (f : F) (S : Finset W) : Prop :=
  (∀ w ∈ S, ¬ (M.workerPrefs w).lt (μ w) (some f)) ∧ (M.firmPrefs f).lt S (roster μ f)

/-- **Stable many-to-one matching.** In a many-to-one matching market with finitely many
workers, the choice `Ch_f(S)` of firm `f` from a set `S` of workers is its most preferred subset of
`S`. A matching `μ` assigns each worker `w` a firm `μ(w) ∈ F̃`, and each firm `f ∈ F̃` the set
`μ(f)` of the workers assigned to it. It is individually rational if `μ(w) ⪰_w ∅` for every worker
`w`, where `f ⪰_w f'` means `f ≻_w f'` or `f = f'`, and `μ(f) = Ch_f(μ(f))` for every firm
`f ∈ F`. A firm `f` and a set `S` of workers block `μ` if `f ⪰_w μ(w)` for every `w ∈ S` and
`S ≻_f μ(f)`. A matching is stable if it is individually rational and no firm and set of workers
block it.

Source: introduced here, for the stable matchings of C. Huang, "Stable matching: an integer
programming approach", Theoretical Economics 18 (2023), 37–63 (read in the published article on
the Econometric Society's website), Section 2.1, Definitions 1 and 2, which are stated there for
finitely many firms and workers. -/
def IsStable (μ : W → Option F) : Prop :=
  M.IsIndividuallyRational μ ∧ ∀ f S, ¬ M.Blocks μ f S

/-! ### Substitutability -/

omit [Fintype W] in
/-- **Substitutable preference.** In a many-to-one matching market, firm `f` has a substitutable
preference if for every finite set `S` of workers and distinct workers `w, w' ∈ S`,
`w ∈ Ch_f(S)` implies `w ∈ Ch_f(S \ {w'})`, where the choice `Ch_f(S)` of `f` from `S` is its
most preferred subset of `S`.

Source: introduced here, for the substitutable preferences of C. Huang, "Stable matching: an
integer programming approach", Theoretical Economics 18 (2023), 37–63 (read in the published
article on the Econometric Society's website), Section 2.1, Definition 3, which are stated there
for finitely many firms and workers. -/
def IsSubstitutable (f : F) : Prop :=
  ∀ (S : Finset W) (w w' : W), w ∈ S → w' ∈ S → w ≠ w' → w ∈ M.choice f S →
    w ∈ M.choice f (S.erase w')

omit [Fintype W] in
-- Substitutability is the substitutes condition of the firm's choice function: a worker chosen
-- from a set is chosen from every subset containing her.
theorem isSubstitutable_iff_substitutes (f : F) :
    M.IsSubstitutable f ↔ (M.choiceFn f).Substitutes := by
  constructor
  · intro h S T hST
    obtain ⟨n, hn⟩ : ∃ n, T.card = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      by_cases hTS : T ⊆ S
      · have hTe : T = S := subset_antisymm hTS hST
        subst hTe
        exact inter_subset_left
      · obtain ⟨w', hw'T, hw'S⟩ := not_subset.1 hTS
        intro w hw
        obtain ⟨hwT, hwS⟩ := mem_inter.1 hw
        have hww' : w ≠ w' := fun e => hw'S (e ▸ hwS)
        have hw₁ : w ∈ M.choice f (T.erase w') :=
          h T w w' (M.choice_subset f T hwT) hw'T hww' hwT
        have hS' : S ⊆ T.erase w' := fun x hx =>
          mem_erase.2 ⟨fun e => hw'S (e ▸ hx), hST hx⟩
        have hcard : (T.erase w').card < n := by
          rw [card_erase_of_mem hw'T, ← hn]
          exact Nat.sub_lt (card_pos.2 ⟨w', hw'T⟩) Nat.one_pos
        exact ih _ hcard (T.erase w') hS' rfl (mem_inter.2 ⟨hw₁, hwS⟩)
  · intro h S w w' _ hw' hww' hwc
    refine h (S.erase w') S (erase_subset _ _) (mem_inter.2 ⟨hwc, ?_⟩)
    exact mem_erase.2 ⟨hww', M.choice_subset f S hwc⟩

/-! ### Demand types -/

omit [Fintype W] in
-- The indicator vector of a set of workers.
def ind (S : Finset W) : W → ℤ := fun w => if w ∈ S then 1 else 0

omit [Fintype W] in
/-- **Demand type.** In a many-to-one matching market, let `ind(S) ∈ {0, 1}^W` be the indicator
vector of a set `S` of workers, and `Ch_f(S)` the choice of firm `f` from `S`, its most preferred
subset of `S`. The demand type of firm `f` is the set `D_f ⊆ {-1, 0, 1}^W` of nonzero vectors
`ind(Ch_f(S)) - ind(Ch_f(S'))` for finite sets of workers `S' ⊊ S ⊆ W`.

Source: introduced here, for the demand types of C. Huang, "Stable matching: an integer
programming approach", Theoretical Economics 18 (2023), 37–63 (read in the published article on
the Econometric Society's website), Section 2.2, Definition 4, which are stated there for finitely
many firms and workers; the source writes `D_f ⊆ {0, 1}^W`, although these differences can have
entries `-1`, as in the source's own examples. -/
def demandType (f : F) : Set (W → ℤ) :=
  {d | d ≠ 0 ∧ ∃ S S' : Finset W, S' ⊂ S ∧ d = ind (M.choice f S) - ind (M.choice f S')}

omit [Fintype W] in
-- The vectors of a demand type have entries `-1`, `0` and `1`.
theorem mem_demandType_entries {f : F} {d : W → ℤ} (hd : d ∈ M.demandType f) (w : W) :
    d w = -1 ∨ d w = 0 ∨ d w = 1 := by
  obtain ⟨-, S, S', -, rfl⟩ := hd
  simp only [Pi.sub_apply, ind]
  split_ifs <;> simp

end Market

-- The matrix whose columns are the vectors of `D`.
def columnMatrix (D : Set (W → ℤ)) : Matrix W D ℤ :=
  Matrix.of fun w d => (d : W → ℤ) w

end MathlibExt.GameTheory.Matching.ManyToOne
