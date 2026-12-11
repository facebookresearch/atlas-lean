/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games

/-!
# Multi-target and one-more preimage games

Targets are messages and preimages are signatures in `Framework.SigScheme`. The finite target
space is nonempty so uniform sampling is defined. A uniform function `Fin N → M` gives independent
uniform targets, including repetitions. Success counts slots, not distinct target values.

Only oracle calls are bounded; no running-time or cryptographic security claim is made.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

@[expose] public section

namespace Cslib.Crypto.Preimage

open Framework
open Cslib.Probability.PMF (uniformOfFintype)

/-- Slots for which the output supplies a verifying preimage. -/
noncomputable def solvedSlots {M PK SK S : Type*} {N : ℕ} (sg : SigScheme M PK SK S)
    (pk : PK) (targets : Fin N → M) (out : Fin N → Option S) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun i => ∃ s, out i = some s ∧ sg.verify pk (targets i) s = true

/-- The ordinary multi-target experiment: output a slot and a preimage, or fail. -/
noncomputable def multiTargetGame {M PK SK S R : Type*} [Fintype M] [Nonempty M]
    (sg : SigScheme M PK SK S) (N : ℕ) (coins : PMF R)
    (A : PK → (Fin N → M) → R → Option (Fin N × S)) : PMF Bool :=
  sg.gen.bind fun kp => (uniformOfFintype (Fin N → M)).bind fun targets =>
    coins.map fun r => match A kp.1 targets r with
      | none => false
      | some (i, s) => sg.verify kp.1 (targets i) s

/-- Adaptive preimage requests on arbitrary targets, bounded along every answer path. -/
abbrev OneMoreAdversary (M PK S R : Type*) (N b : ℕ) :=
  PK → (Fin N → M) → R →
    {c : OracleComp M S (Fin N → Option S) // FreeM.IsQueryBounded b c}

/-- The one-more experiment. Every oracle answer is freshly sampled with the secret key.
The threshold is the budget plus one, regardless of how many requests were actually made. -/
noncomputable def oneMoreGame {M PK SK S R : Type*} [Fintype M] [Nonempty M]
    (sg : SigScheme M PK SK S) (N b : ℕ) (coins : PMF R)
    (A : OneMoreAdversary M PK S R N b) : PMF Bool :=
  sg.gen.bind fun kp => (uniformOfFintype (Fin N → M)).bind fun targets =>
    coins.bind fun r =>
      (FreeM.evalPMF (sg.sign kp.2) (A kp.1 targets r).val).map fun out =>
        decide (b + 1 ≤ (solvedSlots sg kp.1 targets out).card)

/-- Put a single candidate in its selected slot, leaving all other slots unanswered. -/
def singleSlot {S : Type*} {N : ℕ} (out : Option (Fin N × S)) : Fin N → Option S :=
  fun i => out.bind fun p => if p.1 = i then some p.2 else none

/-- A multi-target adversary as a one-more adversary making no preimage requests. -/
def toOneMore {M PK S R : Type*} {N : ℕ}
    (A : PK → (Fin N → M) → R → Option (Fin N × S)) :
    OneMoreAdversary M PK S R N 0 :=
  fun pk targets r =>
    ⟨.pure (singleSlot (A pk targets r)), FreeM.isQueryBounded_pure 0 _⟩

/-- Solved slots are slots, so there are at most `N` of them. -/
private theorem card_solvedSlots_le (N : ℕ) {M PK SK S : Type*}
    (sg : SigScheme M PK SK S) (pk : PK) (targets : Fin N → M) (out : Fin N → Option S) :
    (solvedSlots sg pk targets out).card ≤ N := by
  have h := Finset.card_le_univ (solvedSlots sg pk targets out)
  simpa [Fintype.card_fin] using h

/-- When `N ≤ b`, no output reaches the `b + 1` threshold. -/
private theorem decide_solvedSlots_card_eq_false (N b : ℕ) (hNb : N ≤ b) {M PK SK S : Type*}
    (sg : SigScheme M PK SK S) (pk : PK) (targets : Fin N → M) (out : Fin N → Option S) :
    decide (b + 1 ≤ (solvedSlots sg pk targets out).card) = false := by
  apply decide_eq_false
  have h := card_solvedSlots_le N sg pk targets out
  omega

/-- When `N ≤ b`, the threshold test is constantly `false`, so each key-and-target slice
of the one-more game collapses to the point mass on `false`. -/
private theorem oneMore_slice_eq_pure_false (N b : ℕ) (hNb : N ≤ b) {M PK SK S R : Type*}
    (sg : SigScheme M PK SK S) (coins : PMF R) (A : OneMoreAdversary M PK S R N b)
    (kp : PK × SK) (targets : Fin N → M) :
    (coins.bind fun r =>
      (FreeM.evalPMF (sg.sign kp.2) (A kp.1 targets r).val).map fun out =>
        decide (b + 1 ≤ (solvedSlots sg kp.1 targets out).card)) = PMF.pure false := by
  have hmap : ∀ r : R, (FreeM.evalPMF (sg.sign kp.2) (A kp.1 targets r).val).map
      (fun out => decide (b + 1 ≤ (solvedSlots sg kp.1 targets out).card)) = PMF.pure false := by
    intro r
    have hfun : (fun out => decide (b + 1 ≤ (solvedSlots sg kp.1 targets out).card)) =
        (fun _ => false) := funext fun out =>
      decide_solvedSlots_card_eq_false N b hNb sg kp.1 targets out
    rw [hfun]
    simp only [PMF.map, Function.comp_def, PMF.bind_const]
  simp only [hmap]
  exact PMF.bind_const _ _

/-- A missed single-slot output solves no slots. -/
private theorem solvedSlots_singleSlot_none (N : ℕ) {M PK SK S : Type*}
    (sg : SigScheme M PK SK S) (pk : PK) (targets : Fin N → M) :
    solvedSlots sg pk targets (singleSlot (none : Option (Fin N × S))) = ∅ := by
  have hslot : ∀ j, singleSlot (none : Option (Fin N × S)) j = none := fun j => rfl
  ext j
  simp only [solvedSlots, Finset.mem_filter, Finset.mem_univ, true_and, hslot,
    Finset.notMem_empty]
  constructor
  · rintro ⟨s, hs, -⟩
    exact (Option.some_ne_none s) hs.symm
  · intro h
    cases h

/-- A single-slot output solves exactly its own slot when the candidate verifies. -/
private theorem mem_solvedSlots_singleSlot_some (N : ℕ) {M PK SK S : Type*}
    (sg : SigScheme M PK SK S) (pk : PK) (targets : Fin N → M) (i : Fin N) (s : S) (j : Fin N) :
    j ∈ solvedSlots sg pk targets (singleSlot (some (i, s))) ↔
      j = i ∧ sg.verify pk (targets i) s = true := by
  have hslot : ∀ j, singleSlot (some (i, s)) j = (if i = j then some s else none) := fun j => rfl
  simp only [solvedSlots, Finset.mem_filter, Finset.mem_univ, true_and, hslot]
  by_cases hji : i = j
  · subst hji
    simp only [ite_true, true_and]
    constructor
    · rintro ⟨s', hs', hv'⟩
      simp only [Option.some.injEq] at hs'
      subst hs'
      exact hv'
    · intro hv'
      exact ⟨s, rfl, hv'⟩
  · simp only [hji, ite_false]
    constructor
    · rintro ⟨s', hs', -⟩
      exact absurd hs'.symm (Option.some_ne_none s')
    · rintro ⟨hji', -⟩
      exact absurd hji'.symm hji

/-- The solved slots of a verifying single-slot output are exactly its slot. -/
private theorem solvedSlots_singleSlot_some_of_verify (N : ℕ) {M PK SK S : Type*}
    (sg : SigScheme M PK SK S) (pk : PK) (targets : Fin N → M) (i : Fin N) (s : S)
    (hv : sg.verify pk (targets i) s = true) :
    solvedSlots sg pk targets (singleSlot (some (i, s))) = {i} := by
  ext j
  simp only [mem_solvedSlots_singleSlot_some, Finset.mem_singleton, hv, and_true]

/-- The solved slots of a non-verifying single-slot output are empty. -/
private theorem solvedSlots_singleSlot_some_of_not_verify (N : ℕ) {M PK SK S : Type*}
    (sg : SigScheme M PK SK S) (pk : PK) (targets : Fin N → M) (i : Fin N) (s : S)
    (hv : ¬ sg.verify pk (targets i) s = true) :
    solvedSlots sg pk targets (singleSlot (some (i, s))) = ∅ := by
  ext j
  simp only [mem_solvedSlots_singleSlot_some, Finset.notMem_empty]
  constructor
  · rintro ⟨-, hcon⟩
    exact absurd hcon hv
  · intro h
    cases h

/-- **Multi-target and one-more preimage experiments.** Let `sg` describe a possibly many-to-one
map `f` with domain `domain`: verification accepts exactly domain elements mapping to the target,
and its correct signing algorithm is the secret-key preimage sampler. Honest oracle answers
are valid preimages. The one-more experiment accepts at least `b + 1` solved challenge slots and
has success probability zero when `N ≤ b`. Every ordinary multi-target adversary embeds into
budget zero with exactly the same outcome distribution, hence without probability loss.

No injectivity assumption is imposed on `f`. The target type is finite and nonempty; requests may
name any target, including targets outside the challenge vector. Repeated target values occupy
distinct slots. These experiments motivate hash-and-sign signatures and anonymous-token issuance;
their security is a separate question.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023. -/
public theorem multiTarget_oneMore {M PK SK S : Type*} [Fintype M] [Nonempty M]
    (sg : SigScheme M PK SK S) (f : PK → S → M) (domain : PK → Set S)
    (hverify : ∀ pk y x, sg.verify pk y x = true ↔ x ∈ domain pk ∧ f pk x = y)
    (hcorrect : sg.Correct) :
    (∀ kp ∈ sg.gen.support, ∀ y, ∀ x ∈ (sg.sign kp.2 y).support,
      x ∈ domain kp.1 ∧ f kp.1 x = y) ∧
    (∀ (N b : ℕ) (R : Type*) (coins : PMF R) (A : OneMoreAdversary M PK S R N b),
      N ≤ b → winProb (oneMoreGame sg N b coins A) = 0) ∧
    (∀ (N : ℕ) (R : Type*) (coins : PMF R)
      (A : PK → (Fin N → M) → R → Option (Fin N × S)),
      oneMoreGame sg N 0 coins (toOneMore A) = multiTargetGame sg N coins A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro kp hkp y x hx
    exact (hverify kp.1 y x).mp (hcorrect kp hkp y x hx)
  · intro N b R coins A hNb
    have hmid : ∀ kp : PK × SK, ((uniformOfFintype (Fin N → M)).bind fun targets =>
        coins.bind fun r => (FreeM.evalPMF (sg.sign kp.2) (A kp.1 targets r).val).map fun out =>
          decide (b + 1 ≤ (solvedSlots sg kp.1 targets out).card)) = PMF.pure false := by
      intro kp
      simp only [oneMore_slice_eq_pure_false N b hNb sg coins A kp]
      exact PMF.bind_const _ _
    have hgame : oneMoreGame sg N b coins A = PMF.pure false := by
      simp only [oneMoreGame, hmid]
      exact PMF.bind_const _ _
    simp [hgame]
  · intro N R coins A
    have hslice : ∀ (kp : PK × SK) (targets : Fin N → M),
        (coins.bind fun r =>
          (FreeM.evalPMF (sg.sign kp.2) ((toOneMore A) kp.1 targets r).val).map fun out =>
            decide (0 + 1 ≤ (solvedSlots sg kp.1 targets out).card)) =
        coins.map fun r => match A kp.1 targets r with
          | none => false
          | some (i, s) => sg.verify kp.1 (targets i) s := by
      intro kp targets
      have hpt : ∀ r : R, (FreeM.evalPMF (sg.sign kp.2) ((toOneMore A) kp.1 targets r).val).map
          (fun out => decide (0 + 1 ≤ (solvedSlots sg kp.1 targets out).card)) =
          PMF.pure (match A kp.1 targets r with
            | none => false
            | some (i, s) => sg.verify kp.1 (targets i) s) := by
        intro r
        have hval : ((toOneMore A) kp.1 targets r).val =
            .pure (singleSlot (A kp.1 targets r)) := rfl
        simp only [hval, FreeM.evalPMF_pure', PMF.pure_map]
        congr 1
        cases hA : A kp.1 targets r with
        | none =>
          change decide (0 + 1 ≤ (solvedSlots sg kp.1 targets (singleSlot none)).card) = false
          rw [solvedSlots_singleSlot_none N sg kp.1 targets, Finset.card_empty]
          decide
        | some p =>
          obtain ⟨i, s⟩ := p
          change decide (0 + 1 ≤ (solvedSlots sg kp.1 targets (singleSlot (some (i, s)))).card) =
            sg.verify kp.1 (targets i) s
          cases hv : sg.verify kp.1 (targets i) s with
          | true =>
            rw [solvedSlots_singleSlot_some_of_verify N sg kp.1 targets i s hv,
              Finset.card_singleton]
            decide
          | false =>
            rw [solvedSlots_singleSlot_some_of_not_verify N sg kp.1 targets i s
              (by rw [hv]; decide), Finset.card_empty]
            decide
      have hcomp : (fun r => PMF.pure (match A kp.1 targets r with
          | none => false
          | some (i, s) => sg.verify kp.1 (targets i) s)) =
          PMF.pure ∘ (fun r => match A kp.1 targets r with
            | none => false
            | some (i, s) => sg.verify kp.1 (targets i) s) := rfl
      simp only [hpt, hcomp, PMF.bind_pure_comp]
    simp only [oneMoreGame, multiTargetGame, hslice]

end Cslib.Crypto.Preimage
