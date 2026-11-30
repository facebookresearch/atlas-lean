/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.OmegaRun
public import CSLibExt.Security.InformationFlow.LowEquivalence
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Constant-time programs as leakage noninterference

The small-step semantics is supplied as a labelled transition system with an optional store
projection, program entry configurations, complete endpoints, and evaluated guard values. In the
structured language, the entries have an ordinary store and the given program still to execute;
complete endpoints are all `skip` configurations, including `⟨⊥, skip⟩`. The predicate also works
with other transition systems that supply these data. It does not enforce the operational rules
or require determinism, safety or termination.

## References

* José Bacelar Almeida, Manuel Barbosa, Gilles Barthe, François Dupressoir and Michael Emmi,
  [Verifying Constant-Time Implementations][almeida2016], *25th USENIX Security Symposium*,
  2016, pp. 53–70. See §3, Figures 5–6 and Examples 1–3, pp. 57–58 (array stores,
  observations and Definition 1), and Appendix A, §§A.2–A.3, pp. 69–70 (the separate
  infinite-run clause of Definition 3).

[almeida2016]: https://www.usenix.org/system/files/conference/usenixsecurity16/sec16_paper_almeida.pdf
-/

public section

namespace Cslib.Security.InformationFlow

variable {Config Label Prog Var Val Obs : Type*}

/-- **Branch-observing leakage.** At each configuration `c`, `observe c` is a list of tagged
observations. Its Boolean branch tags, in order, are exactly the singleton `[b]` when
`branchValue c = some b` and the empty list when `branchValue c = none`. In the while semantics,
`branchValue` gives the evaluated guard at the active `if` or `while` (also under sequencing), and
is absent elsewhere. Other tags can occur anywhere in the list and may record, for example, memory
indices or operands. An empty list emits no event. -/
structure BranchObservingLeakage (branchValue : Config → Option Bool) (Obs : Type*) where
  observe : Config → List (Bool ⊕ Obs)
  branch_tags (c : Config) : (observe c).filterMap (Sum.elim some (fun _ => none)) =
    (branchValue c).toList

namespace BranchObservingLeakage

/-- **Leakage with extra events.** Construct a branch-observing model that emits the available
Boolean guard value first, followed by the given list of extra events. At a configuration without
a guard, only the extra events are emitted. -/
def ofExtras (branchValue : Config → Option Bool) (extras : Config → List Obs) :
    BranchObservingLeakage branchValue Obs where
  observe c := (branchValue c).toList.map Sum.inl ++ (extras c).map Sum.inr
  branch_tags c := by cases branchValue c <;> simp [List.filterMap_map, Function.comp_def]

/-- **Observations of a model with extra events.** If the configuration has no guard value, its
observations are exactly the right-tagged extra events; otherwise the left-tagged guard value
precedes those events. -/
theorem observe_of_extras (branchValue : Config → Option Bool) (extras : Config → List Obs)
    (c : Config) : (ofExtras branchValue extras).observe c =
      match branchValue c with
      | none => (extras c).map Sum.inr
      | some b => Sum.inl b :: (extras c).map Sum.inr := by
  cases h : branchValue c <;> simp [ofExtras, h]

end BranchObservingLeakage

private noncomputable def publicPolicy (X : Set Var) (x : Var) : Bool :=
  open Classical in if x ∈ X then false else true

private def arrayCell (arrays : Option (Var → ℕ → Val)) (x : Var) (i : ℕ) : Option Val :=
  arrays.map (fun s => s x i)

variable (lts : LTS Config Label) (initial : Prog → Set Config) (final : Set Config)
  (store : Config → Option (Var → ℕ → Val)) {branchValue : Config → Option Bool}
  (L : BranchObservingLeakage branchValue Obs) (Xᵢ Xₒ : Set Var) (p : Prog)

/-- **Constant-time security.** Fix a program `p`, its entry configurations `initial p`, a set
`final` of complete endpoints, a small-step transition system `lts`, and an optional array store
`store` on configurations. An ordinary store assigns each variable a total array indexed by
naturals. Agreement on a variable set is `LowEquiv` at the low Boolean level, on whole arrays of
optional cell values: a cell has its value tagged `some` at an ordinary store and `none` at an
error store. Thus two error stores agree on every set, and an error and an ordinary store agree
exactly when the public set is empty. This convention fills in array agreement at `⊥`, which the
source does not specify; an empty public set always imposes no cell comparisons.

For each pair of finite runs starting in `initial p` and ending in `final`, agreement on `Xᵢ` at
entry and on `Xₒ` at exit requires equal concatenations of the lists emitted by `L`. A run of `n`
steps contributes the observations of configurations `0` through `n` inclusive, even when
`n = 0`; the sequence beyond `n` is ignored. The two lengths may differ. In the while semantics,
`final` contains all `skip` configurations, including `⟨⊥, skip⟩` after a failed assertion, which is
complete but unsafe. A blocked assumption takes no step and is a stuck non-exit; an error with a
residual command other than `skip` is likewise not complete. An empty list emits no event.

For each pair of infinite runs starting in `initial p`, agreement on `Xᵢ` requires that the
observation lists agree at every position, including empty lists at their respective positions.
This follows the structured while-program specification here and is stronger than the infinite
clause of the source's Definition 3, which compares concatenated traces with silence as the
identity. Inserting an empty frame can preserve the concatenation but break positionwise equality.
There is no output condition in this clause and no comparison between a finite and an infinite
run. The transition labels witness steps but do not themselves constitute leakage. The supplied
semantics and its entry, exit and guard designations specify which program executions are tested.

See Almeida, Barbosa, Barthe, Dupressoir and Emmi, *Verifying Constant-Time Implementations*,
§3, Definition 1 (pp. 57–58) for the finite policy, and Appendix A, §§A.2–A.3, Definition 3
(pp. 69–70) for the separate comparison of infinite runs. -/
def ConstantTimeSecure : Prop :=
  (∀ (α β : ℕ → Config) (m n : ℕ),
    α 0 ∈ initial p → β 0 ∈ initial p → lts.FiniteRun α m → lts.FiniteRun β n →
      α m ∈ final → β n ∈ final →
      LowEquiv (publicPolicy Xᵢ) false (arrayCell (store (α 0))) (arrayCell (store (β 0))) →
      LowEquiv (publicPolicy Xₒ) false (arrayCell (store (α m))) (arrayCell (store (β n))) →
      (List.range (m + 1)).flatMap (fun i => L.observe (α i)) =
        (List.range (n + 1)).flatMap (fun i => L.observe (β i))) ∧
  (∀ (α β : ℕ → Config),
    α 0 ∈ initial p → β 0 ∈ initial p → lts.OmegaRun α → lts.OmegaRun β →
      LowEquiv (publicPolicy Xᵢ) false (arrayCell (store (α 0))) (arrayCell (store (β 0))) →
      ∀ i, L.observe (α i) = L.observe (β i))

private theorem lowEquiv_publicPolicy_iff {X : Set Var} {s t : Var → ℕ → Val} :
    LowEquiv (publicPolicy X) false s t ↔ ∀ x ∈ X, ∀ i, s x i = t x i := by
  rw [show false = (⊥ : Bool) from rfl, lowEquiv_bot_iff]
  classical
  constructor
  · intro h x hx i
    exact congrFun (h x (ite_eq_left hx)) i
  · intro h x hx
    by_cases hm : x ∈ X
    · exact funext (h x hm)
    · have hhigh : publicPolicy X x = true := ite_eq_right hm
      rw [hhigh] at hx
      cases hx

/-- **Constant-time security via pointwise array agreement.** For the supplied transition system,
program entries, complete endpoints, optional array stores and branch-observing leakage, low
equivalence can be checked cellwise at every natural index of every public variable. Compare the
optional cell values: `some` at an ordinary store and `none` at an error store. For complete
finite runs of `p`, including failures ending in `skip` in the while semantics, agreement on `Xᵢ`
at entry and `Xₒ` at the endpoint implies equality of the concatenated observations through that
endpoint, including for zero-step runs. For infinite runs of `p`, agreement on `Xᵢ` at entry
implies equality of the observation lists at every position. -/
theorem constantTimeSecure_iff : ConstantTimeSecure lts initial final store L Xᵢ Xₒ p ↔
    (∀ (α β : ℕ → Config) (m n : ℕ),
      α 0 ∈ initial p → β 0 ∈ initial p → lts.FiniteRun α m → lts.FiniteRun β n →
        α m ∈ final → β n ∈ final →
        (∀ x ∈ Xᵢ, ∀ i, (store (α 0)).map (fun s => s x i) =
          (store (β 0)).map (fun s => s x i)) →
        (∀ x ∈ Xₒ, ∀ i, (store (α m)).map (fun s => s x i) =
          (store (β n)).map (fun s => s x i)) →
        (List.range (m + 1)).flatMap (fun i => L.observe (α i)) =
          (List.range (n + 1)).flatMap (fun i => L.observe (β i))) ∧
    (∀ (α β : ℕ → Config),
      α 0 ∈ initial p → β 0 ∈ initial p → lts.OmegaRun α → lts.OmegaRun β →
        (∀ x ∈ Xᵢ, ∀ i, (store (α 0)).map (fun s => s x i) =
          (store (β 0)).map (fun s => s x i)) →
        ∀ i, L.observe (α i) = L.observe (β i)) := by
  simp only [ConstantTimeSecure, lowEquiv_publicPolicy_iff, arrayCell]

end Cslib.Security.InformationFlow
