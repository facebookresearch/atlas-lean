/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ControlTheory.DiscreteTimeSystem
public import Mathlib.Topology.Compactness.Compact

/-!
# Safe and permitted runs with compact input spaces

For a continuous deterministic update, require each state to lie in a closed set
and every state-input pair to lie in a closed permission set. If the permitted
starts and the input space are compact, feasibility on every finite horizon is
equivalent to existence of a single infinite safe and permitted run.
-/

@[expose] public section

namespace ControlTheory

variable {X U : Type*}

/-- A horizon of length `h` checks states through time `h` and inputs strictly before `h`. -/
def SafePermittedThrough (S : Cslib.FLTS X U) (safe : ℕ → Set X)
    (permit : ℕ → Set (X × U)) (x : X) (input : ℕ → U) (h : ℕ) : Prop :=
  (∀ n ≤ h, trajectory S x input n ∈ safe n) ∧
    ∀ n < h, (trajectory S x input n, input n) ∈ permit n

variable [TopologicalSpace X] [TopologicalSpace U]

private theorem continuous_prefixState (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2)) (starts : Set X) (n : ℕ) :
    Continuous (fun p : ↑starts × (ℕ → U) => trajectory S p.1.val p.2 n) := by
  induction n with
  | zero =>
    simp only [trajectory_zero]
    exact continuous_subtype_val.comp continuous_fst
  | succ n ih =>
    simp only [trajectory_succ]
    exact step.comp (ih.prodMk ((continuous_apply n).comp continuous_snd))

private theorem isClosed_safePermittedThrough (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2)) (starts : Set X)
    (safe : ℕ → Set X) (permit : ℕ → Set (X × U)) (h : ℕ)
    (closedSafe : ∀ n, IsClosed (safe n)) (closedPermit : ∀ n, IsClosed (permit n)) :
    IsClosed {p : ↑starts × (ℕ → U) | SafePermittedThrough S safe permit p.1.val p.2 h} := by
  let stateAt (n : ℕ) (p : ↑starts × (ℕ → U)) := trajectory S p.1.val p.2 n
  let pairAt (n : ℕ) (p : ↑starts × (ℕ → U)) := (stateAt n p, p.2 n)
  let stateChecks := ⋂ n : ℕ, ⋂ (_ : n ≤ h), (stateAt n) ⁻¹' safe n
  let pairChecks := ⋂ n : ℕ, ⋂ (_ : n < h), (pairAt n) ⁻¹' permit n
  have asInter : {p : ↑starts × (ℕ → U) | SafePermittedThrough S safe permit p.1.val p.2 h} =
      stateChecks ∩ pairChecks := by
    ext p
    simp only [SafePermittedThrough, stateChecks, pairChecks, stateAt, pairAt,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  rw [asInter]
  apply IsClosed.inter
  · exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      (closedSafe n).preimage (continuous_prefixState S step starts n)
  · exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      (closedPermit n).preimage ((continuous_prefixState S step starts n).prodMk
        ((continuous_apply n).comp continuous_snd))

/-- Compact starting states and input streams turn feasibility at every finite horizon
into one infinite run. No compactness of the ambient state space is required. -/
theorem exists_compactSafeRun_iff [CompactSpace U] (S : Cslib.FLTS X U)
    (step : Continuous (fun p : X × U => S.tr p.1 p.2)) (starts : Set X)
    (compact : IsCompact starts) (safe : ℕ → Set X) (permit : ℕ → Set (X × U))
    (closedSafe : ∀ n, IsClosed (safe n)) (closedPermit : ∀ n, IsClosed (permit n)) :
    (∃ x ∈ starts, ∃ input : ℕ → U,
      (∀ n, trajectory S x input n ∈ safe n) ∧
        ∀ n, (trajectory S x input n, input n) ∈ permit n) ↔
      ∀ h, ∃ x ∈ starts, ∃ input : ℕ → U, SafePermittedThrough S safe permit x input h := by
  constructor
  · rintro ⟨x, start, input, safeRun, allowed⟩ h
    exact ⟨x, start, input, fun n _ => safeRun n, fun n _ => allowed n⟩
  · intro prefixes
    let : CompactSpace ↑starts := isCompact_iff_compactSpace.mp compact
    let feasible (h : ℕ) : Set (↑starts × (ℕ → U)) :=
      {p | SafePermittedThrough S safe permit p.1.val p.2 h}
    have nested (h : ℕ) : feasible (h + 1) ⊆ feasible h := by
      intro p hp
      exact ⟨fun n hn => hp.1 n (Nat.le_succ_of_le hn),
        fun n hn => hp.2 n (Nat.lt_succ_of_lt hn)⟩
    have nonempty (h : ℕ) : (feasible h).Nonempty := by
      obtain ⟨x, start, input, checks⟩ := prefixes h
      exact ⟨(⟨x, start⟩, input), checks⟩
    have closed (h : ℕ) : IsClosed (feasible h) :=
      isClosed_safePermittedThrough S step starts safe permit h closedSafe closedPermit
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      feasible nested nonempty (closed 0).isCompact closed
    have each (h : ℕ) : SafePermittedThrough S safe permit p.1.val p.2 h :=
      Set.mem_iInter.mp hp h
    exact ⟨p.1.val, p.1.property, p.2, fun n => (each n).1 n le_rfl,
      fun n => (each (n + 1)).2 n (Nat.lt_succ_self n)⟩

end ControlTheory
