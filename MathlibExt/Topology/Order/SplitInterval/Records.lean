/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic

/-!
# Coordinates on a partially split interval
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1

/-- The point of the closed unit interval $[0,1]$ given by an interior coordinate
$s\in(0,1)$: the same real number $s$, viewed in $[0,1]$.

Source: introduced here, for the partially split intervals of this module. -/
abbrev level (s : O) : I := ⟨s.val, s.property.1.le, s.property.2.le⟩

lemma level_injective : Injective level := fun _ _ h =>
  Subtype.ext (congrArg (fun z : I => (z : ℝ)) h)

/-- **Compatible cut records.** For $S\subseteq(0,1)$, the set of pairs $(x,\beta)$ with
$x\in[0,1]$ and $\beta\colon S\to\{0,1\}$ (Booleans, $0$ for false and $1$ for true) such that,
for every $s\in S$, $\beta_s=1$ whenever $s<x$ and $\beta_s=0$ whenever $x<s$; at $x=s$ the bit
$\beta_s$ is free. The $S$-split interval $X_S$ is this set with the subspace topology of
$[0,1]\times\{0,1\}^S$, where $\{0,1\}$ is discrete and the product carries the product
topology.

Source: introduced here, for the partially split intervals of this module. -/
@[expose]
def records (S : Set O) : Set (I × (S → Bool)) :=
  {p | ∀ s : S, (p.1 ≤ level s ∨ p.2 s = true) ∧ (level s ≤ p.1 ∨ p.2 s = false)}

local notation "R(" S ")" => {p // p ∈ records S}
variable {S : Set O}
/-- The base coordinate $x\in[0,1]$ of a record $(x,\beta)$ of the $S$-split interval.

Source: introduced here, for the partially split intervals of this module. -/
abbrev base (p : R(S)) : I := p.val.1
/-- The bit $\beta_s\in\{0,1\}$ at $s\in S$ of a record $(x,\beta)$ of the $S$-split interval.

Source: introduced here, for the partially split intervals of this module. -/
abbrev bit (p : R(S)) (s : S) : Bool := p.val.2 s

lemma base_cont : Continuous (base (S := S)) := continuous_fst.comp continuous_subtype_val
lemma bit_cont (s : S) : Continuous (fun p : R(S) => bit p s) :=
  (continuous_apply s).comp (continuous_snd.comp continuous_subtype_val)

lemma records_closed (S : Set O) : IsClosed (records S) := by
  have e : records S = ⋂ s : S, {p : I × (S → Bool) |
      (p.1 ≤ level s ∨ p.2 s = true) ∧ (level s ≤ p.1 ∨ p.2 s = false)} := by
    ext p; simp [records]
  rw [e]; apply isClosed_iInter; intro s
  have c : Continuous (fun p : I × (S → Bool) => p.2 s) := (continuous_apply s).comp continuous_snd
  exact ((isClosed_le continuous_fst continuous_const).union (isClosed_eq c continuous_const)).inter
    ((isClosed_le continuous_const continuous_fst).union (isClosed_eq c continuous_const))

instance compactSpace (S : Set O) : CompactSpace (R(S)) :=
  isCompact_iff_compactSpace.mp (records_closed S).isCompact

lemma bit_before {p : R(S)} {s : S} (h : base p < level s) : bit p s = false :=
  (p.property s).2.resolve_left h.not_ge
lemma bit_after {p : R(S)} {s : S} (h : level s < base p) : bit p s = true :=
  (p.property s).1.resolve_left h.not_ge

/-- **Marks.** For $x\in[0,1]$ and a side $b\in\{0,1\}$, the record of the $S$-split interval
with base $x$ whose bit at $s\in S$ is $1$ for $s<x$, $b$ for $s=x$ and $0$ for $x<s$. Side $0$
gives the lower mark $x^-$ and side $1$ the upper mark $x^+$.

Source: introduced here, for the partially split intervals of this module. -/
@[expose]
def mark (S : Set O) (x : I) (b : Bool) : R(S) := by
  classical
  refine ⟨(x, fun s => if level s < x then true else if level s = x then b else false), ?_⟩
  intro s
  change (x ≤ level s ∨ _ = true) ∧ (level s ≤ x ∨ _ = false)
  rcases lt_trichotomy (level s.val) x with h | h | h
  · exact ⟨Or.inr (by exact ite_eq_left_iff.mpr (fun hn => (hn h).elim)), Or.inl h.le⟩
  · exact ⟨Or.inl h.ge, Or.inl h.le⟩
  · refine ⟨Or.inl h.le, Or.inr ?_⟩
    change (if level s.val < x then true else if level s.val = x then b else false) = false
    simp only [h.not_gt, h.ne', ite_false]

lemma mark_base (x : I) (b : Bool) : base (mark S x b) = x := rfl
lemma own_bit (s : S) (b : Bool) : bit (mark S (level s) b) s = b := by simp [bit, mark]

lemma eq_record {p q : R(S)} (e : base p = base q) (h : ∀ s, bit p s = bit q s) : p = q :=
  Subtype.ext (Prod.ext e (funext h))

lemma equal_off {p q : R(S)} (e : base p = base q) (s : S) (h : base p ≠ level s) :
    bit p s = bit q s := by
  rcases lt_or_gt_of_ne h with H | H
  · exact (bit_before H).trans (bit_before (e ▸ H)).symm
  · exact (bit_after H).trans (bit_after (e ▸ H)).symm

lemma at_cut (p : R(S)) (s : S) (e : base p = level s) : p = mark S (level s) (bit p s) := by
  apply eq_record e; intro t
  by_cases h : s = t
  · subst t; rw [own_bit]
  · apply equal_off e; rw [e]; exact fun H => h (Subtype.ext (level_injective H))

lemma mark_cases (p : R(S)) : ∃ b, p = mark S (base p) b := by
  by_cases h : ∃ s : S, base p = level s
  · obtain ⟨s, hs⟩ := h; exact ⟨bit p s, hs.symm ▸ at_cut p s hs⟩
  · refine ⟨false, eq_record (p := p) (q := mark S (base p) false) rfl ?_⟩
    exact fun s => equal_off (p := p) (q := mark S (base p) false) rfl s (fun hs => h ⟨s, hs⟩)

/-- **A partial split of the closed interval doubles exactly the prescribed interior points.**
Over an ordinary coordinate every point is a lower or an upper mark. These two marks are
distinct exactly when the coordinate is one of the designated split points.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem marked_fibers (S : Set O) (x : I) :
    (∀ p : R(S), base p = x → p = mark S x false ∨ p = mark S x true) ∧
    (mark S x false ≠ mark S x true ↔ ∃ s : S, x = level s) := by
  constructor
  · intro p eq; obtain ⟨b, h⟩ := mark_cases p; cases b
    · exact Or.inl (eq ▸ h)
    · exact Or.inr (eq ▸ h)
  · constructor
    · intro ne; by_contra h; apply ne
      apply eq_record (p := mark S x false) (q := mark S x true) rfl
      exact fun s => equal_off (p := mark S x false) (q := mark S x true) rfl s
        (fun hs => h ⟨s, hs⟩)
    · rintro ⟨s, rfl⟩ eq
      have := congrArg (fun p => bit p s) eq; simp only [own_bit] at this; contradiction

end Topology.SplitInterval
