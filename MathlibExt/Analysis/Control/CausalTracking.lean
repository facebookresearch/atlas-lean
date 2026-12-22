/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-scenario tests for causal tracking

A scenario gives an observation stream, a target interval at each time and a permitted
interval for each increment. The output may use the history through the current time.
If the increment limits are observable by the end of each step, it suffices to solve
the problem separately for every pair of scenarios. The pairwise solutions need not
agree with one another. The family and the time horizon need not be finite.
-/

@[expose] public section

namespace MathlibExt.Analysis.Control

open Finset

variable {Ω E : Type*}

/-- Scenarios `x` and `y` have identical observations through time `k`, inclusive. -/
def CommonPast (o : Ω → ℕ → E) (x y : Ω) (k : ℕ) : Prop := ∀ j ≤ k, o x j = o y j

/-- A single trajectory stays in the target bands `[L,U]` and its step from `i` to
`i + 1` lies in `[a i,b i]`. The increment bounds may have either sign. -/
def TracksBands (L U a b f : ℕ → ℝ) : Prop :=
  ∀ i, (L i ≤ f i ∧ f i ≤ U i) ∧ (f i + a i ≤ f (i + 1) ∧ f (i + 1) ≤ f i + b i)

/-- One trajectory per scenario, with identical outputs whenever the observed histories
are identical. Neither the targets nor the scenario itself need be observable. -/
def CausalTrack (o : Ω → ℕ → E) (L U a b F : Ω → ℕ → ℝ) : Prop :=
  (∀ x, TracksBands (L x) (U x) (a x) (b x) (F x)) ∧
    ∀ x y k, CommonPast o x y k → F x k = F y k

variable {o : Ω → ℕ → E} {L U a b : Ω → ℕ → ℝ}

private theorem travel {l u p q f : ℕ → ℝ} (h : TracksBands l u p q f) {k n : ℕ} (hk : k ≤ n) :
    f k + (∑ i ∈ range n, p i) - (∑ i ∈ range k, p i) ≤ f n ∧
    f n ≤ f k + (∑ i ∈ range n, q i) - (∑ i ∈ range k, q i) := by
  induction n, hk using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [sum_range_succ, sum_range_succ]
    constructor <;> linarith only [ih.1, ih.2, (h n).2.1, (h n).2.2]

/-- Propagate each lower target back along its own scenario to a shared history and
then forward to the requested time. The supremum of these bounds is the pointwise
least causal track exactly when no such bound exceeds its destination's ceiling.
The step bounds are ordered and determined by observations through the step's end. -/
theorem isLeast_causalTrack_iff (hab : ∀ x i, a x i ≤ b x i)
    (known : ∀ x y i, CommonPast o x y (i + 1) → a x i = a y i ∧ b x i = b y i)
    (L U : Ω → ℕ → ℝ) :
    let A := fun x n => ∑ i ∈ range n, a x i
    let B := fun x n => ∑ i ∈ range n, b x i
    IsLeast {F | CausalTrack o L U a b F}
      (fun x s => sSup {r : ℝ | ∃ y t k, k ≤ s ∧ k ≤ t ∧ CommonPast o x y k ∧
        r = L y t - B y t + B y k + A x s - A x k}) ↔
    ∀ x y s t k, k ≤ s → k ≤ t → CommonPast o x y k →
      L y t - B y t + B y k + A x s - A x k ≤ U x s := by
  let A (x : Ω) (n : ℕ) := ∑ i ∈ range n, a x i
  let B (x : Ω) (n : ℕ) := ∑ i ∈ range n, b x i
  let S (x : Ω) (s : ℕ) := {r : ℝ | ∃ y t k, k ≤ s ∧ k ≤ t ∧ CommonPast o x y k ∧
    r = L y t - B y t + B y k + A x s - A x k}
  let F (x : Ω) (s : ℕ) := sSup (S x s)
  have forced {G : Ω → ℕ → ℝ} (hg : CausalTrack o L U a b G) (x : Ω) (s : ℕ) :
      G x s ∈ upperBounds (S x s) := by
    rintro _ ⟨y, t, k, hs, ht, h, rfl⟩
    unfold A B
    linarith only [(travel (hg.1 x) hs).1, (travel (hg.1 y) ht).2,
      (hg.1 y t).1.1, hg.2 x y k h]
  constructor
  · intro best x y s t k hs ht h
    have hf : CausalTrack o L U a b F := best.1
    exact (forced hf x s ⟨y, t, k, hs, ht, h, rfl⟩).trans (hf.1 x s).1.2
  intro ok
  have own (x : Ω) (s : ℕ) : L x s ∈ S x s :=
    ⟨x, s, s, le_rfl, le_rfl, fun _ _ => rfl, by ring⟩
  have top (x : Ω) (s : ℕ) : U x s ∈ upperBounds (S x s) := by
    rintro _ ⟨y, t, k, hs, ht, h, rfl⟩
    exact ok x y s t k hs ht h
  have below (x : Ω) (s : ℕ) {r : ℝ} (hr : r ∈ S x s) : r ≤ F x s :=
    le_csSup ⟨_, top x s⟩ hr
  have bound (x : Ω) (s : ℕ) {r : ℝ} (hr : r ∈ upperBounds (S x s)) : F x s ≤ r :=
    csSup_le ⟨_, own x s⟩ hr
  have step (x : Ω) (s : ℕ) : A x (s + 1) = A x s + a x s := sum_range_succ _ _
  have same (x z : Ω) (s : ℕ) (h : CommonPast o x z s) : F x s ≤ F z s := by
    apply bound
    rintro _ ⟨y, t, k, hs, ht, g, rfl⟩
    have eq (n : ℕ) (hn : n ≤ s) : A x n = A z n := by
      refine sum_congr rfl fun i hi => (known x z i ?_).1
      exact fun j hj => h j (hj.trans ((mem_range.mp hi).trans_le hn))
    apply below
    refine ⟨y, t, k, hs, ht, fun j hj => (h j (hj.trans hs)).symm.trans (g j hj), ?_⟩
    rw [eq s le_rfl, eq k hs]
  change IsLeast {G | CausalTrack o L U a b G} F
  refine ⟨⟨?_, fun x z s h => le_antisymm (same x z s h)
    (same z x s fun j hj => (h j hj).symm)⟩, fun G hg x s => bound x s (forced hg x s)⟩
  intro x s
  refine ⟨⟨below x s (own x s), bound x s (top x s)⟩, ?_, ?_⟩
  · apply le_sub_iff_add_le.mp
    apply bound
    rintro _ ⟨y, t, k, hs, ht, g, rfl⟩
    apply le_sub_iff_add_le.mpr
    exact below x (s + 1) ⟨y, t, k, hs.trans s.le_succ, ht, g, by rw [step]; ring⟩
  · apply bound
    rintro _ ⟨y, t, k, hs, ht, g, rfl⟩
    rcases Nat.lt_or_eq_of_le hs with hks | rfl
    · have h := below x s (r := L y t - B y t + B y k + A x s - A x k)
        ⟨y, t, k, Nat.le_of_lt_succ hks, ht, g, rfl⟩
      linarith only [step x s, h, hab x s]
    · have h := below x s (r := L y t - B y t + B y s + A x s - A x s)
        ⟨y, t, s, le_rfl, by omega, fun j hj => g j (by omega), rfl⟩
      have e : B y (s + 1) = B y s + b y s := sum_range_succ _ _
      linarith only [h, e, (known x y s g).2]

/-- A causal solution exists for the entire family if and only if every two scenarios
can be tracked together. For each pair, including a repeated scenario, the two paths
need only agree up to the times when the observations still agree. -/
theorem causalTrack_iff_pairs (hab : ∀ x i, a x i ≤ b x i)
    (known : ∀ x y i, CommonPast o x y (i + 1) → a x i = a y i ∧ b x i = b y i)
    (L U : Ω → ℕ → ℝ) :
    (∃ F, CausalTrack o L U a b F) ↔
      ∀ x y, ∃ f g, TracksBands (L x) (U x) (a x) (b x) f ∧
        TracksBands (L y) (U y) (a y) (b y) g ∧ ∀ k, CommonPast o x y k → f k = g k := by
  constructor
  · rintro ⟨F, hf⟩ x y
    exact ⟨F x, F y, hf.1 x, hf.1 y, hf.2 x y⟩
  · intro pair
    have best := (isLeast_causalTrack_iff hab known L U).2 (by
      intro x y s t k hs ht h
      obtain ⟨f, g, hf, hg, e⟩ := pair x y
      linarith only [(travel hf hs).1, (travel hg ht).2, (hg t).1.1, (hf s).1.2, e k h])
    exact ⟨_, best.1⟩

end MathlibExt.Analysis.Control
