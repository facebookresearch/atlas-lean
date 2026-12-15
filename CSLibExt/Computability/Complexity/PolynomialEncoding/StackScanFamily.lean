/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackScanKeepingFuel

/-!
# Compose a fixed number of bounded scans

Nested scans need only one checked row program. Each enclosing scan supplies
its index, then restores its private workspace before returning. The family
of scans is fixed in finite control, not read from the input.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function Computability StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Read one stack at a row of the preserving scan.** Only three private slots are changed.

Source: derived here. -/
theorem reusedScanStore_apply (k : Fin 5 ↪ K) (S : Store K) (i : ℕ) (j : K) :
    reusedScanStore k S i j =
      if j = k 3 then List.replicate i true ++ S j else
      if j = k 2 then encodeNat i else
      if j = k 1 then (S (k 0)).drop i else S j := by
  have h31 : k 3 ≠ k 1 := k.injective.ne (by decide)
  let T := update S (k 1) (S (k 0))
  change (update (setTwo T (k 1) (k 2) ((T (k 1)).drop i) (encodeNat (0 + i)))
    (k 3) (List.replicate i true ++ T (k 3))) j = _
  have hT1 : T (k 1) = S (k 0) := update_self _ _ _
  have hT3 : T (k 3) = S (k 3) := update_of_ne h31 _ _
  rw [hT1, hT3, Nat.zero_add]
  by_cases h3 : j = k 3
  · subst j
    simp only [update_self, ite_true]
  by_cases h2 : j = k 2
  · subst j
    simp only [setTwo, update_of_ne h3, update_self, ite_eq_right h3, ite_true]
  by_cases h1 : j = k 1
  · subst j
    simp only [setTwo, update_of_ne h3, update_of_ne h2, update_self,
      ite_eq_right h3, ite_eq_right h2, ite_true]
  simp only [T, setTwo, update_of_ne h3, update_of_ne h2, update_of_ne h1,
    ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]

/-- **Nest the supplied scans around the given finite-control row program.**

Source: derived here. -/
noncomputable def scanFamily : List (Fin 5 ↪ K) → Program K Bool → Program K Bool
  | [], test => test
  | k :: ks, test => scanKeepingFuel k (scanFamily ks test)

/-- **The charged cost of a fixed-depth family of bounded scans.**

Source: derived here. -/
def scanFamilyCost (n perRow : ℕ) : ℕ → ℕ
  | 0 => perRow
  | depth + 1 => 2 * n + 2 +
      ((n + 1) * (scanFamilyCost n perRow depth + 2 * n + 6) + (n + 1 + (n + 1 + 1)))

/-- **Universal check on tuples of the requested length with every entry below `n`.**

Source: derived here. -/
def allScanRows (n : ℕ) : ℕ → (List ℕ → Bool) → Prop
  | 0, passes => passes [] = true
  | depth + 1, passes => ∀ i < n, allScanRows n depth (fun js => passes (i :: js))

/-- **The input requirements for each private scan and every reached row.** The scan at each
level has a physical count of `n` and four empty private slots when it starts.

Source: derived here. -/
def ScanFamilyReady (n perRow : ℕ) (test : Program K Bool) :
    List (Fin 5 ↪ K) → Store K → (List ℕ → Bool) → Prop
  | [], S, passes => CounterRowWorks test perRow S (passes [])
  | k :: ks, S, passes =>
      (S (k 0)).length = n ∧ S (k 1) = [] ∧ S (k 2) = [] ∧ S (k 3) = [] ∧ S (k 4) = [] ∧
        ∀ i < n,
          ScanFamilyReady n perRow test ks (reusedScanStore k S i) (fun js => passes (i :: js))

open Classical in
/-- **Compose the actual runs of a fixed-depth family of scans.** On success the entire initial
store is restored; an early rejection is exactly a failed row.

Source: derived here. -/
theorem scanFamily_run (n perRow : ℕ) (test : Program K Bool) (ks : List (Fin 5 ↪ K))
    (S : Store K) (passes : List ℕ → Bool) (h : ScanFamilyReady n perRow test ks S passes) :
    CounterRowWorks (scanFamily ks test) (scanFamilyCost n perRow ks.length) S
      (decide (allScanRows n ks.length passes)) := by
  induction ks generalizing S passes with
  | nil =>
    have hb : decide (allScanRows n 0 passes) = passes [] := by
      unfold allScanRows
      cases passes [] <;> simp only [decide_true, Bool.false_eq_true, decide_false]
    change CounterRowWorks test perRow S (passes []) at h
    simpa only [List.length_nil, scanFamily, scanFamilyCost, hb] using h
  | cons k ks ih =>
    rcases h with ⟨hn, h1, h2, h3, h4, hs⟩
    let P := scanFamily ks test
    let C := scanFamilyCost n perRow ks.length
    let testRow (i : ℕ) := decide (allScanRows n ks.length (fun js => passes (i :: js)))
    have hr (i : ℕ) (hi : i < (S (k 0)).length) :
        CounterRowWorks P C (reusedScanStore k S i) (testRow i) :=
      ih _ _ (hs i (hn ▸ hi))
    have hRun := scanKeepingFuel_run k P S C testRow h1 h2 h3 h4 hr
    rw [hn] at hRun
    change Works (scanKeepingFuel k P)
      (2 * n + 2 + ((n + 1) * (C + 2 * n + 6) + (n + 1 + (n + 1 + 1)))) S
      (if ∀ i < n, testRow i = true then some (true, S) else none) at hRun
    have hALL : (∀ i < n, testRow i = true) ↔ allScanRows n (ks.length + 1) passes := by
      simp only [testRow, decide_eq_true_eq, allScanRows]
    change CounterRowWorks (scanKeepingFuel k P) (scanFamilyCost n perRow (ks.length + 1)) S
      (decide (allScanRows n (ks.length + 1) passes))
    by_cases hall : allScanRows n (ks.length + 1) passes
    · left
      simpa only [decide_eq_true hall, ite_eq_left (hALL.mpr hall), scanFamilyCost] using hRun
    · right
      refine ⟨decide_eq_false hall, ?_⟩
      have hno : ¬ ∀ i < n, testRow i = true := fun h => hall (hALL.mp h)
      simpa only [ite_eq_right hno, scanFamilyCost] using hRun

end Cslib.Complexity.PolynomialEncoding.StackWords
