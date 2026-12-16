/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafTargetFold
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackScanFamily
import Mathlib.Tactic.GCongr

/-!
# Check unique coverage of all original target leaves

The source fold has supplied the canonical list of target occurrences.
A target of degree one must occur exactly once. Other vertices impose
no requirement in this phase.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- Both queries share the current canonical index and their clearing scratch.
def multiplicityDegreeSlots : Fin 7 ↪ Fin 8 := ⟨![0, 1, 3, 4, 5, 6, 7], by decide⟩

def multiplicityTargetSlots : Fin 7 ↪ Fin 8 := ⟨![2, 1, 3, 4, 5, 6, 7], by decide⟩

/-- **Check exact-once coverage when the current vertex is an original target leaf.**

Source: derived here. -/
noncomputable def stackTargetMultiplicity (k : Fin 8 ↪ K) : Program K Bool :=
  bind (stackFramedOnce (multiplicityDegreeSlots.trans k)) fun leaf =>
    bind (stackFramedOnce (multiplicityTargetSlots.trans k)) fun once =>
      pure (if leaf then once else true)

-- Bound the two checked occurrence queries and their finite-control result.
def targetMultiplicityCost (L T N : ℕ) : ℕ :=
  stackFramedOnceCost L N + (stackFramedOnceCost T N + 1)

/-- **Actual run of the original target coverage condition at one vertex.**

Source: derived here. -/
theorem stackTargetMultiplicity_run (k : Fin 8 ↪ K) (S : Store K) (s : TreeCode)
    (hs : SimpleEdgeList s) (v : Fin s.1.length) (targets : List ℕ)
    (h0 : S (k 0) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h1 : S (k 1) = encodeNat v.val) (h2 : S (k 2) = bitEncode targets)
    (he : ∀ i : Fin 8, 3 ≤ i.val → S (k i) = []) :
    Works (stackTargetMultiplicity k)
      (targetMultiplicityCost (S (k 0)).length (S (k 2)).length (S (k 1)).length) S
      (some (decide ((graph s).degree v = 1 → targets.count v.val = 1), S)) := by
  let a := multiplicityDegreeSlots.trans k
  let b := multiplicityTargetSlots.trans k
  have hA : ∀ i : Fin 7, 2 ≤ i.val → 3 ≤ (multiplicityDegreeSlots i).val := by decide
  have hB : ∀ i : Fin 7, 2 ≤ i.val → 3 ≤ (multiplicityTargetSlots i).val := by decide
  have hp := stackLeafDegree_run a S s hs v h0 h1 fun i hi => he _ (hA i hi)
  have hq := stackFramedOnceNat_run b S targets v.val h2 h1 fun i hi => he _ (hB i hi)
  let leaf := decide ((graph s).degree v = 1)
  let once := decide (targets.count v.val = 1)
  let finish (leaf once : Bool) : Program K Bool := pure (if leaf then once else true)
  let more (leaf : Bool) := bind (stackFramedOnce b) (finish leaf)
  have hEq : (if leaf then once else true) =
      decide ((graph s).degree v = 1 → targets.count v.val = 1) := by
    by_cases h : (graph s).degree v = 1 <;> simp [leaf, once, h]
  rw [← hEq]
  exact bind_some (q := more) hp (bind_some (q := finish leaf) hq (pure_run _ S))

-- The first eight stacks implement one local test.
def targetMultiplicityRowStacks (k : Fin 12 ↪ K) : Fin 8 ↪ K where
  toFun i := k (Fin.castLE (by decide : 8 ≤ 12) i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun j : Fin 12 => j.val) (k.injective h))

-- Reuse the full physical target count; the private binary counter is the row index.
def targetMultiplicityCounterStacks (k : Fin 12 ↪ K) : Fin 5 ↪ K :=
  (⟨![8, 9, 1, 10, 11], by decide⟩ : Fin 5 ↪ Fin 12).trans k

/-- **Scan every target leaf for exact-once coverage by the emitted source rows.**

Source: derived here. -/
noncomputable def stackScanTargetMultiplicity (k : Fin 12 ↪ K) : Program K Bool :=
  scanKeepingFuel (targetMultiplicityCounterStacks k)
    (stackTargetMultiplicity (targetMultiplicityRowStacks k))

open Classical in
/-- **Actual polynomial-time coverage check.** A positive answer restores the complete store.
The same test remains exact when the canonical occurrence list is reversed.

Source: derived here. -/
theorem stackScanTargetMultiplicity_run (k : Fin 12 ↪ K) (S : Store K) (s : TreeCode)
    (hs : SimpleEdgeList s) (targets : List ℕ)
    (h0 : S (k 0) = bitEncode (s.2.map Prod.fst ++ s.2.map Prod.snd))
    (h1 : S (k 1) = []) (h2 : S (k 2) = bitEncode targets)
    (h8 : (S (k 8)).length = s.1.length)
    (he : ∀ i : Fin 12, 3 ≤ i.val → i ≠ 8 → S (k i) = []) :
    let n := s.1.length
    let cost := targetMultiplicityCost (S (k 0)).length (S (k 2)).length n
    Works (stackScanTargetMultiplicity k)
      (2 * n + 2 + ((n + 1) * (cost + 2 * n + 6) + (n + 1 + (n + 1 + 1)))) S
      (if ∀ v : Leaf s, targets.count v.1.val = 1 then some (true, S) else none) := by
  let n := s.1.length
  let cost := targetMultiplicityCost (S (k 0)).length (S (k 2)).length n
  let F := targetMultiplicityCounterStacks k
  let R := targetMultiplicityRowStacks k
  let P := stackTargetMultiplicity R
  let passes (i : ℕ) := if h : i < n then
    decide ((graph s).degree ⟨i, h⟩ = 1 → targets.count i = 1) else false
  have hRow (i : ℕ) (hi : i < (S (F 0)).length) :
      CounterRowWorks P cost (reusedScanStore F S i) (passes i) := by
    have hi' : i < n := by
      change i < (S (k 8)).length at hi
      rwa [h8] at hi
    let T := reusedScanStore F S i
    let v : Fin s.1.length := ⟨i, hi'⟩
    have hT (j : Fin 12) (h₁ : j ≠ 1) (h₉ : j ≠ 9) (h₁₀ : j ≠ 10) : T (k j) = S (k j) := by
      change reusedScanStore F S i (k j) = S (k j)
      have a : k j ≠ F 1 := k.injective.ne h₉
      have b : k j ≠ F 2 := k.injective.ne h₁
      have c : k j ≠ F 3 := k.injective.ne h₁₀
      simp only [reusedScanStore_apply, ite_eq_right a, ite_eq_right b, ite_eq_right c]
    have hT1 : T (k 1) = encodeNat i := by
      change reusedScanStore F S i (F 2) = encodeNat i
      have h : F 2 ≠ F 3 := F.injective.ne (by decide)
      simp only [reusedScanStore_apply, ite_eq_right h, ite_true]
    have hE (j : Fin 8) (hj : 3 ≤ j.val) : T (R j) = [] := by
      let w : Fin 12 := Fin.castLE (by decide : 8 ≤ 12) j
      have hlo : 3 ≤ w.val := hj
      have hhi : w.val < 8 := j.isLt
      have h₁ : w ≠ 1 := by intro H; rw [H] at hlo; omega
      have h₈ : w ≠ 8 := by intro H; rw [H] at hhi; omega
      have h₉ : w ≠ 9 := by intro H; rw [H] at hhi; omega
      have h₁₀ : w ≠ 10 := by intro H; rw [H] at hhi; omega
      exact (hT w h₁ h₉ h₁₀).trans (he w hlo h₈)
    have hT0 : T (R 0) = S (k 0) := hT 0 (by decide) (by decide) (by decide)
    have hT2 : T (R 2) = S (k 2) := hT 2 (by decide) (by decide) (by decide)
    have h := stackTargetMultiplicity_run R T s hs v targets (hT0.trans h0) hT1
      (hT2.trans h2) hE
    have hb : targetMultiplicityCost (T (R 0)).length (T (R 2)).length (T (R 1)).length ≤ cost := by
      rw [hT0, hT2, show T (R 1) = encodeNat i from hT1]
      have hiLen := leaf_fold_index_length hi'.le
      dsimp only [cost, targetMultiplicityCost, stackFramedOnceCost]
      gcongr
    refine Or.inl ?_
    simpa only [passes, dite_eq_left hi', v] using h.mono hb
  have h := scanKeepingFuel_run F P S cost passes (he 9 (by decide) (by decide)) h1
    (he 10 (by decide) (by decide)) (he 11 (by decide) (by decide)) hRow
  change (S (F 0)).length = n at h8
  rw [h8] at h
  have hAll : (∀ i < n, passes i = true) ↔ ∀ v : Leaf s, targets.count v.1.val = 1 := by
    constructor
    · intro H v
      have hv : v.1.val < n := v.1.isLt
      have H' := H v.1.val hv
      simp only [passes, dite_eq_left hv, decide_eq_true_eq] at H'
      exact H' v.2
    · intro H i hi
      simp only [passes, dite_eq_left hi, decide_eq_true_eq]
      intro hv
      exact H ⟨⟨i, hi⟩, hv⟩
  simpa only [stackScanTargetMultiplicity, hAll] using h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
