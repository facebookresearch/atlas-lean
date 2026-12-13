/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Order.Lattice

/-!
# Certificates for accumulated costs under switching

At each step an action changes the state and incurs a real cost. A reserve must cover both
the current stopping cost and each possible step followed by the reserve at the next state.
For arbitrary actions, testing finite words decides whether a reserve exists below a given cap.
Now suppose there are finitely many actions, and the state maps, step costs and stopping cost
are continuous. If every word of a fixed positive length costs no more than stopping immediately
at its start, shorter words already attain the least reserve, which is continuous. Without that
block condition, assume instead the state space is compact and word costs are bounded above at
each starting state. Then the finite horizons converge uniformly to the least reserve exactly
when that reserve is continuous.
-/

public section

open Set Filter Finset
open scoped Topology

namespace MathlibExt.OrbitCertificates

variable {A X : Type*}

/-- **Accumulated cost of a finite action word with a terminal charge.**
Starting at $x$, an action $i$ incurs $c_i(x)$ and moves to $T_i(x)$. A finite list is read
from left to right. After its last step the stopping cost $a$ at the final state is added;
the empty word costs just $a(x)$. All costs are real and may have either sign.

Source: defined here. -/
@[expose] def payoff (T : A → X → X) (c : A → X → ℝ) (a : X → ℝ) : List A → X → ℝ
  | [], x => a x
  | i :: w, x => c i x + payoff T c a w (T i x)

variable {T : A → X → X} {c : A → X → ℝ} {a : X → ℝ}

private lemma dominated {v : X → ℝ} (ha : a ≤ v) (hs : ∀ i x, c i x + v (T i x) ≤ v x)
    (w : List A) (x : X) : payoff T c a w x ≤ v x := by
  induction w generalizing x with
  | nil => exact ha x
  | cons i w ih => exact (add_le_add_right (ih (T i x)) _).trans (hs i x)

/-- **All finite word costs determine the least reserve below a prescribed cap.**
For arbitrary state and action sets and real step and stopping costs, a real reserve between
$a$ and a cap $b$ satisfying $c_i(x)+v(T_i x)\le v(x)$ for every action exists exactly when
every finite word at every start costs at most $b(x)$. In that case the pointwise supremum of
the word costs is the least such reserve. No global bound across starting states is required.

Source: proved here. -/
theorem capped_iff (T : A → X → X) (c : A → X → ℝ) (a b : X → ℝ) :
    (∀ x w, payoff T c a w x ≤ b x) ↔
      IsLeast {v : X → ℝ | a ≤ v ∧ v ≤ b ∧ ∀ i x, c i x + v (T i x) ≤ v x}
        (fun x ↦ ⨆ w, payoff T c a w x) := by
  constructor
  · intro H
    have bd x : BddAbove (Set.range fun w ↦ payoff T c a w x) :=
      ⟨b x, fun _ ⟨w, eq⟩ ↦ eq ▸ H x w⟩
    have atWord x w := le_ciSup (bd x) w
    refine ⟨⟨fun x ↦ atWord x [], fun x ↦ ciSup_le (H x), fun i x ↦ ?_⟩, ?_⟩
    · apply (le_sub_iff_add_le').mp; apply ciSup_le; intro w
      exact (le_sub_iff_add_le').mpr (atWord x (i :: w))
    · rintro v ⟨hv, _, hs⟩ x; exact ciSup_le fun w ↦ dominated hv hs w x
  · intro h x w; exact (dominated h.1.1 h.1.2.2 w x).trans (h.1.2.1 x)

private def words [Fintype A] [DecidableEq A] : ℕ → Finset (List A)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun i ↦ (words n).image (List.cons i))

private lemma mem_words [Fintype A] [DecidableEq A] (n : ℕ) (w : List A) :
    w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih => cases w with
    | nil => simp [words]
    | cons i w => simp [words, ih]

/-- **Finite-horizon reserve for a switching system.**
At a state $x$ and horizon $n$, take the supremum of the payoffs of all words of length at most
$n$, including the empty word. For finitely many actions this is a finite maximum; for arbitrary
action sets the real supremum is intended for word costs bounded above at the starting state.

Source: defined here. -/
@[expose] noncomputable def horizon (T : A → X → X) (c : A → X → ℝ) (a : X → ℝ) (n : ℕ)
    (x : X) : ℝ := sSup ((fun w ↦ payoff T c a w x) '' {w | w.length ≤ n})

private lemma finite_max [Fintype A] [DecidableEq A] (n : ℕ) (x : X) :
    horizon T c a n x = (words n).sup' (show (words n : Finset (List A)).Nonempty from
      ⟨[], (mem_words n []).mpr (Nat.zero_le n)⟩) (fun w ↦ payoff T c a w x) := by
  rw [Finset.sup'_eq_csSup_image]; unfold horizon
  congr 2; ext w; exact (mem_words n w).symm

private lemma horizon_greatest [Finite A] (n : ℕ) (x : X) :
    IsGreatest ((fun w ↦ payoff T c a w x) '' {w | w.length ≤ n}) (horizon T c a n x) := by
  classical
  let _ := Fintype.ofFinite A
  rw [finite_max]; constructor
  · obtain ⟨w, hw, eq⟩ := Finset.exists_mem_eq_sup' (s := words n)
      (show (words n : Finset (List A)).Nonempty from ⟨[], (mem_words n []).mpr (Nat.zero_le n)⟩)
      (fun w ↦ payoff T c a w x)
    exact ⟨w, (mem_words n w).mp hw, eq.symm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact le_sup' (fun z ↦ payoff T c a z x) ((mem_words n w).mpr hw)

private lemma horizon_cont [TopologicalSpace X] [Finite A] (hT : ∀ i, Continuous (T i))
    (hc : ∀ i, Continuous (c i)) (ha : Continuous a) (n : ℕ) : Continuous (horizon T c a n) := by
  classical
  let _ := Fintype.ofFinite A
  have H (w : List A) : Continuous (payoff T c a w) := by
    induction w with
    | nil => exact ha
    | cons i w ih => exact (hc i).add (ih.comp (hT i))
  simp_rw [show horizon T c a n = fun x ↦ (words n).sup' _ (fun w ↦ payoff T c a w x) from
    funext (finite_max n)]
  exact Continuous.finset_sup'_apply _ fun w _ ↦ H w

/-- **A single block test gives a finite, continuous least reserve.**
For finitely many continuous state maps and real step costs on a topological space and a
continuous stopping cost $a$, suppose every word of length $n+1$ costs at most $a(x)$ when
started at $x$. The horizon-$n$ reserve is then continuous and is the least reserve above $a$
that covers every first step and continuation, even among reserves not assumed continuous.
At each state the supremum over words of arbitrary length is attained by a word of length at
most $n$. A maximizing word may depend on the state.

Source: proved here. -/
theorem finite_block [TopologicalSpace X] [Finite A] (hT : ∀ i, Continuous (T i))
    (hc : ∀ i, Continuous (c i)) (ha : Continuous a) (n : ℕ)
    (block : ∀ x w, w.length = n + 1 → payoff T c a w x ≤ a x) :
    Continuous (horizon T c a n) ∧ (IsLeast
      {v : X → ℝ | a ≤ v ∧ ∀ i x, c i x + v (T i x) ≤ v x} (horizon T c a n)) ∧
      ∀ x, ∃ w : List A, w.length ≤ n ∧ IsGreatest (range fun z ↦ payoff T c a z x)
        (payoff T c a w x) := by
  have stop x : a x ≤ horizon T c a n x := (horizon_greatest n x).2 ⟨[], Nat.zero_le n, rfl⟩
  have step (i : A) (x : X) : c i x + horizon T c a n (T i x) ≤ horizon T c a n x := by
    obtain ⟨w, hw, eq⟩ := (horizon_greatest (T := T) (c := c) (a := a) n (T i x)).1
    rw [← eq]; change payoff T c a (i :: w) x ≤ _; change w.length ≤ n at hw
    by_cases h : w.length < n
    · exact (horizon_greatest n x).2 ⟨i :: w, by simp; omega, rfl⟩
    · exact (block x (i :: w) (by simp; omega)).trans (stop x)
  refine ⟨horizon_cont hT hc ha n, ⟨⟨stop, step⟩, ?_⟩, ?_⟩
  · rintro v ⟨hv, hs⟩ x
    obtain ⟨w, _, eq⟩ := (horizon_greatest (T := T) (c := c) (a := a) n x).1
    rw [← eq]; exact dominated hv hs w x
  · intro x; obtain ⟨w, hw, eq⟩ := (horizon_greatest (T := T) (c := c) (a := a) n x).1
    refine ⟨w, hw, mem_range_self w, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact (dominated stop step v x).trans eq.ge

/-- **Continuity of the full reserve is equivalent to uniform exhaustion by finite horizons.**
On a compact state space with finitely many continuous actions, continuous real step costs and
a continuous stopping cost, suppose the costs of all words are bounded above at each start.
The pointwise supremum of all word costs is continuous exactly when the finite-horizon reserves
converge to it uniformly in the starting state. The bounds may depend on the starting state.

Source: proved here. -/
theorem uniform_horizons_iff [TopologicalSpace X] [CompactSpace X] [Finite A]
    (hT : ∀ i, Continuous (T i)) (hc : ∀ i, Continuous (c i)) (ha : Continuous a)
    (bd : ∀ x, BddAbove (range fun w ↦ payoff T c a w x)) :
    TendstoUniformly (horizon T c a) (fun x ↦ ⨆ w, payoff T c a w x) atTop ↔
      Continuous (fun x ↦ ⨆ w, payoff T c a w x) := by
  have cont := horizon_cont hT hc ha
  refine ⟨fun h ↦ h.continuous (.of_forall cont), fun h ↦ ?_⟩
  have mono : Monotone (horizon T c a) := by
    intro n m hn x; obtain ⟨w, hw, eq⟩ := (horizon_greatest (T := T) (c := c) (a := a) n x).1
    rw [← eq]; exact (horizon_greatest m x).2 ⟨w, le_trans hw hn, rfl⟩
  apply Monotone.tendstoUniformly_of_forall_tendsto cont mono h; intro x
  apply tendsto_atTop_isLUB (fun _ _ h ↦ mono h x); constructor
  · rintro _ ⟨n, rfl⟩; obtain ⟨w, _, eq⟩ := (horizon_greatest (T := T) (c := c) (a := a) n x).1
    change horizon T c a n x ≤ _; rw [← eq]; exact le_ciSup (bd x) w
  · intro b hb; apply ciSup_le; intro w
    have hmem : w ∈ {v : List A | v.length ≤ w.length} := Nat.le_refl _
    exact ((horizon_greatest w.length x).2 ⟨w, hmem, rfl⟩).trans (hb (mem_range_self w.length))

end MathlibExt.OrbitCertificates
