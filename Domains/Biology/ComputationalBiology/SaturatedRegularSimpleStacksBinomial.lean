/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto
import MathlibExt.Combinatorics.Lists.RaneyCycleLemma
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Binomial enumeration of saturated 2-regular simple stacks

A stack is parsed into ordered paired intervals and isolated vertices. At every level, saturation
forces all exposed isolated vertices to form a single run of at most two. Hence each vertex of
its ordered hierarchy records its number of children, the length of this run, and the slot of
its insertion. A terminal vertex must have a nonempty run (including the root when there are
no pairs and the original stack is nonempty).

A list of records with total child count one less than its length represents a single ordered
hierarchy exactly when its proper prefixes have nonnegative sum of `(number of children) - 1`.
Raney's lemma gives one good rotation of each word of `k + 1` records and total child count `k`.
With `t` nonempty runs, choosing their
locations and which are doubled gives two binomial factors. The remaining child slots are a
weak composition of `t - 1` across `k + 1 + t` entries, giving the third factor.

## References

* [Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
  2-regular simple stacks* (Corollary 1, equation (3.4), p. 12)][guo2023semibijective].
-/

public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

open Finset Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

private abbrev Arc := ℕ × ℕ
private abbrev Diagram := Finset Arc

/-- The allowed arcs of the half-open interval `[a,b)`, with one interior position required. -/
private def InInterval (a b : ℕ) (p : Arc) : Prop :=
  a ≤ p.1 ∧ p.1 + 1 < p.2 ∧ p.2 < b

/-- Disjoint endpoints and no crossing: two intervals are separated or strictly nested. -/
private def Apart (p q : Arc) : Prop :=
  p.2 < q.1 ∨ q.2 < p.1 ∨ (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

private theorem Apart.symm {p q : Arc} (h : Apart p q) : Apart q p := by
  unfold Apart at *
  tauto

private structure IntervalStack (a b : ℕ) (P : Diagram) : Prop where
  bounds : ∀ p ∈ P, InInterval a b p
  apart : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Apart p q

private theorem intervalStack_iff (n : ℕ) (P : Diagram) :
    IntervalStack 0 n P ↔ IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) P := by
  rw [isStructure_unit_iff]
  constructor
  · intro h
    refine ⟨fun p hp => ⟨(h.bounds p hp).2.1, (h.bounds p hp).2.2⟩, ?_, ?_⟩
    · intro p hp q hq hne
      have h₁ := h.bounds p hp
      have h₂ := h.bounds q hq
      have h₃ := h.apart p hp q hq hne
      simp only [InInterval, Apart] at *
      omega
    · intro p hp q hq hcross
      have hne : p ≠ q := fun h => (lt_irrefl _) (h ▸ hcross.1)
      have h₃ := h.apart p hp q hq hne
      simp only [Apart] at h₃
      omega
  · rintro ⟨hb, hd, hc⟩
    refine ⟨fun p hp => ⟨Nat.zero_le _, hb p hp⟩, ?_⟩
    intro p hp q hq hne
    have h₁ := hb p hp
    have h₂ := hb q hq
    have h₃ := hd p hp q hq hne
    have h₄ := hc p hp q hq
    have h₅ := hc q hq p hp
    unfold Apart
    omega

private theorem IntervalStack.mono {a b a' b' : ℕ} {P Q : Diagram} (h : IntervalStack a b P)
    (hPQ : Q ⊆ P) (ha : a' ≤ a) (hb : b ≤ b') : IntervalStack a' b' Q := by
  refine ⟨fun p hp => ?_, fun p hp q hq => h.apart p (hPQ hp) q (hPQ hq)⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.bounds p (hPQ hp)
  exact ⟨ha.trans h₁, h₂, h₃.trans_le hb⟩

private theorem IntervalStack.empty (a b : ℕ) : IntervalStack a b ∅ := by
  constructor <;> simp

private theorem IntervalStack.eq_empty {a b : ℕ} {P : Diagram} (h : IntervalStack a b P)
    (hle : b ≤ a + 2) : P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := h.bounds p hp
  omega

private theorem intervalStack_insert {a b : ℕ} {P : Diagram} {p : Arc} (hp : p ∉ P) :
    IntervalStack a b (insert p P) ↔ IntervalStack a b P ∧ InInterval a b p ∧
      ∀ q ∈ P, Apart p q := by
  constructor
  · intro h
    refine ⟨h.mono (subset_insert _ _) le_rfl le_rfl, h.bounds p (mem_insert_self _ _), ?_⟩
    exact fun q hq => h.apart p (mem_insert_self _ _) q (mem_insert_of_mem hq)
      (fun he => hp (he.symm ▸ hq))
  · rintro ⟨hP, hp', ha⟩
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases mem_insert.1 hq with rfl | hq
      · exact hp'
      · exact hP.bounds q hq
    · intro q hq r hr hqr
      obtain hq' := mem_insert.1 hq
      obtain hr' := mem_insert.1 hr
      rcases hq' with rfl | hq' <;> rcases hr' with rfl | hr'
      · exact (hqr rfl).elim
      · exact ha _ hr'
      · exact (ha _ hq').symm
      · exact hP.apart q hq' r hr' hqr

private theorem intervalStack_union {a c d b : ℕ} {P Q : Diagram}
    (hP : IntervalStack a c P) (hQ : IntervalStack d b Q) (hac : a ≤ d) (hcb : c ≤ b)
    (hcd : c ≤ d) : IntervalStack a b (P ∪ Q) := by
  have hP' := hP.mono (Subset.refl _) le_rfl hcb
  have hQ' := hQ.mono (Subset.refl _) hac le_rfl
  refine ⟨fun p hp => ?_, ?_⟩
  · rcases mem_union.1 hp with hp | hp
    · exact hP'.bounds p hp
    · exact hQ'.bounds p hp
  · intro p hp q hq hne
    rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
    · exact hP.apart p hp q hq hne
    · exact Or.inl ((hP.bounds p hp).2.2.trans_le (hcd.trans (hQ.bounds q hq).1))
    · exact Or.inr (Or.inl ((hP.bounds q hq).2.2.trans_le (hcd.trans (hQ.bounds p hp).1)))
    · exact hQ.apart p hp q hq hne

private theorem intervalStack_parent {a r b : ℕ} {P Q : Diagram} (har : a + 1 < r) (hrb : r < b)
    (hP : IntervalStack (a + 1) r P) (hQ : IntervalStack (r + 1) b Q) :
    IntervalStack a b (insert (a, r) (P ∪ Q)) := by
  have hu := intervalStack_union hP hQ (by omega) hrb.le (by omega)
  have hn : (a, r) ∉ P ∪ Q := by
    intro hm
    obtain ⟨hl, -, -⟩ := hu.bounds _ hm
    exact (Nat.not_succ_le_self a) hl
  refine (intervalStack_insert hn).2 ⟨hu.mono (Subset.refl _) (by omega) le_rfl,
    ⟨le_rfl, har, hrb⟩, ?_⟩
  intro q hq
  rcases mem_union.1 hq with hq | hq
  · exact Or.inr (Or.inr (Or.inl ⟨(hP.bounds q hq).1, (hP.bounds q hq).2.2⟩))
  · exact Or.inl ((hQ.bounds q hq).1)

/-- Motzkin expressions, with an ordered tail after either a single vertex or a paired interval. -/
private inductive Forest
  | nil
  | dot (tail : Forest)
  | arc (inside tail : Forest)
  deriving DecidableEq

namespace Forest

private def length : Forest → ℕ
  | nil => 0
  | dot f => f.length + 1
  | arc f g => f.length + g.length + 2

private def arcs : Forest → ℕ
  | nil => 0
  | dot f => f.arcs
  | arc f g => f.arcs + g.arcs + 1

private def Proper : Forest → Prop
  | nil => True
  | dot f => f.Proper
  | arc f g => 0 < f.length ∧ f.Proper ∧ g.Proper

private def diagram (a : ℕ) : Forest → Diagram
  | nil => ∅
  | dot f => f.diagram (a + 1)
  | arc f g => insert (a, a + 1 + f.length)
      (f.diagram (a + 1) ∪ g.diagram (a + 2 + f.length))

private theorem diagram_valid {f : Forest} (h : f.Proper) (a : ℕ) :
    IntervalStack a (a + f.length) (f.diagram a) := by
  induction f generalizing a with
  | nil => exact IntervalStack.empty _ _
  | dot f ih =>
    have h' := ih h (a + 1)
    exact h'.mono (by simp [diagram]) (by omega) (by simp [length]; omega)
  | arc f g ihf ihg =>
    obtain ⟨hf, hf', hg⟩ := h
    have h₁ := ihf hf' (a + 1)
    have h₂ := ihg hg (a + 2 + f.length)
    have hr : a + 1 + f.length + 1 = a + 2 + f.length := by omega
    have hb : a + 2 + f.length + g.length = a + (f.length + g.length + 2) := by omega
    change IntervalStack a (a + (f.length + g.length + 2))
      (insert (a, a + 1 + f.length) (f.diagram (a + 1) ∪ g.diagram (a + 2 + f.length)))
    exact intervalStack_parent (by omega) (by omega) h₁ (by rwa [hr, ← hb])

private theorem diagram_card {f : Forest} (h : f.Proper) (a : ℕ) : (f.diagram a).card = f.arcs := by
  induction f generalizing a with
  | nil => rfl
  | dot f ih => exact ih h (a + 1)
  | arc f g ihf ihg =>
    obtain ⟨-, hf, hg⟩ := h
    have h₁ := diagram_valid hf (a + 1)
    have h₂ := diagram_valid hg (a + 2 + f.length)
    have hd : Disjoint (f.diagram (a + 1)) (g.diagram (a + 2 + f.length)) := by
      refine Finset.disjoint_left.2 fun p hp hq => ?_
      have hp' := h₁.bounds p hp
      have hq' := h₂.bounds p hq
      simp only [InInterval] at hp' hq'
      omega
    have hn : (a, a + 1 + f.length) ∉ f.diagram (a + 1) ∪ g.diagram (a + 2 + f.length) := by
      intro hm
      rcases mem_union.1 hm with hm | hm
      · have := (h₁.bounds _ hm).1; simp at this
      · have := (h₂.bounds _ hm).1; omega
    simp only [diagram, arcs, card_insert_of_notMem hn, card_union_of_disjoint hd, ihf hf, ihg hg]

end Forest

private theorem first_arc_decomposition {a b r : ℕ} {P : Diagram} (h : IntervalStack a b P)
    (hr : (a, r) ∈ P) :
    let I := P.filter (fun p => p.2 < r)
    let O := P.filter (fun p => r < p.1)
    IntervalStack (a + 1) r I ∧ IntervalStack (r + 1) b O ∧ P = insert (a, r) (I ∪ O) := by
  dsimp only
  have sep (p : Arc) (hp : p ∈ P) (hne : p ≠ (a, r)) :
      (a < p.1 ∧ p.2 < r) ∨ r < p.1 := by
    have h' := h.apart (a, r) hr p hp hne.symm
    have hh := h.bounds p hp
    simp only [Apart, InInterval] at h' hh
    omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.1 hp
    have hne : p ≠ (a, r) := by rintro rfl; omega
    have hs := sep p hp hne
    have hb := h.bounds p hp
    simp only [InInterval] at hb ⊢
    omega
  · intro p hp q hq
    exact h.apart p (mem_filter.1 hp).1 q (mem_filter.1 hq).1
  · intro p hp
    obtain ⟨hp, hpr⟩ := mem_filter.1 hp
    have hb := h.bounds p hp
    simp only [InInterval] at hb ⊢
    omega
  · intro p hp q hq
    exact h.apart p (mem_filter.1 hp).1 q (mem_filter.1 hq).1
  · ext p
    simp only [mem_insert, mem_union, mem_filter]
    constructor
    · intro hp
      by_cases he : p = (a, r)
      · exact Or.inl he
      · rcases sep p hp he with hs | hs
        · exact Or.inr (Or.inl ⟨hp, hs.2⟩)
        · exact Or.inr (Or.inr ⟨hp, hs⟩)
    · rintro (rfl | ⟨hp, -⟩ | ⟨hp, -⟩)
      · exact hr
      · exact hp
      · exact hp

private theorem forest_exists (n a : ℕ) (P : Diagram) (h : IntervalStack a (a + n) P) :
    ∃ f : Forest, f.Proper ∧ f.length = n ∧ f.diagram a = P := by
  induction n using Nat.strong_induction_on generalizing a P with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨.nil, trivial, rfl, (h.eq_empty (by omega)).symm⟩
    by_cases ha : ∃ r, (a, r) ∈ P
    · obtain ⟨r, hr⟩ := ha
      obtain ⟨-, hr₁, hr₂⟩ := h.bounds (a, r) hr
      obtain ⟨hI, hO, hdecomp⟩ := first_arc_decomposition h hr
      let m := r - a - 1
      let t := a + n - (r + 1)
      have hm : a + 1 + m = r := by dsimp [m]; omega
      have ht : r + 1 + t = a + n := by dsimp [t]; omega
      have hi : IntervalStack (a + 1) (a + 1 + m) (P.filter fun p => p.2 < r) := by rwa [hm]
      have ho : IntervalStack (r + 1) (r + 1 + t) (P.filter fun p => r < p.1) := by rwa [ht]
      obtain ⟨f, hf, hfl, hfd⟩ := ih m (by dsimp [m]; omega) (a + 1) _ hi
      obtain ⟨g, hg, hgl, hgd⟩ := ih t (by dsimp [t]; omega) (r + 1) _ ho
      refine ⟨.arc f g, ⟨by omega, hf, hg⟩, ?_, ?_⟩
      · simp only [Forest.length, hfl, hgl]; omega
      · simp only [Forest.diagram]
        rw [hfl, hm, show a + 2 + m = r + 1 by omega, hfd, hgd]
        exact hdecomp.symm
    · have h' : IntervalStack (a + 1) (a + 1 + (n - 1)) P := by
        refine ⟨?_, h.apart⟩
        intro p hp
        obtain ⟨hl, hm, hr⟩ := h.bounds p hp
        have hne : p.1 ≠ a := fun he => ha ⟨p.2, by simpa [← he] using hp⟩
        exact ⟨by omega, hm, by omega⟩
      obtain ⟨f, hf, hfl, hfd⟩ := ih (n - 1) (by omega) (a + 1) P h'
      exact ⟨.dot f, hf, by simp only [Forest.length, hfl]; omega, hfd⟩


/-! ### Saturation at the outermost level and within each pair -/

private def Maximal (a b : ℕ) (P : Diagram) : Prop :=
  ∀ q ∉ P, ¬ IntervalStack a b (insert q P)

namespace Forest

/-- Root-level free vertices: the positions not in any of the closed arc intervals. -/
private def Exposed (f : Forest) (a z : ℕ) : Prop :=
  a ≤ z ∧ z < a + f.length ∧ ∀ p ∈ f.diagram a, z < p.1 ∨ p.2 < z

private theorem exposed_nil (a z : ℕ) : ¬ Forest.nil.Exposed a z := by
  rintro ⟨h₁, h₂, -⟩
  simp [length] at h₂
  omega

private theorem exposed_dot {f : Forest} (hf : f.Proper) (a z : ℕ) :
    (Forest.dot f).Exposed a z ↔ z = a ∨ f.Exposed (a + 1) z := by
  have ha (p : Arc) (hp : p ∈ f.diagram (a + 1)) := (f.diagram_valid hf (a + 1)).bounds p hp
  simp only [Exposed, length, diagram]
  constructor
  · rintro ⟨hz, hu, hp⟩
    by_cases he : z = a
    · exact Or.inl he
    · exact Or.inr ⟨by omega, by omega, hp⟩
  · rintro (rfl | ⟨hz, hu, hp⟩)
    · exact ⟨by omega, by omega, fun p hp => Or.inl (ha p hp).1⟩
    · exact ⟨by omega, by omega, hp⟩

private theorem exposed_arc {i f : Forest} (h : (Forest.arc i f).Proper) (a z : ℕ) :
    (Forest.arc i f).Exposed a z ↔ f.Exposed (a + 2 + i.length) z := by
  have hi := i.diagram_valid h.2.1 (a + 1)
  let r := a + 1 + i.length
  simp only [Exposed, length, diagram]
  constructor
  · rintro ⟨hz, hu, hp⟩
    have hr := hp (a, r) (mem_insert_self _ _)
    refine ⟨by dsimp [r] at hr; omega, by omega, fun p hq => ?_⟩
    exact hp p (mem_insert_of_mem (mem_union_right _ hq))
  · rintro ⟨hz, hu, hp⟩
    refine ⟨by omega, by omega, fun p hq => ?_⟩
    rcases mem_insert.1 hq with rfl | hq
    · exact Or.inr (by omega)
    rcases mem_union.1 hq with hq | hq
    · have hh := (hi.bounds _ hq).2.2
      exact Or.inr (by omega)
    · exact hp p hq

private theorem max_nil (a : ℕ) : Maximal a (a + Forest.nil.length) (Forest.nil.diagram a) := by
  intro p hp h
  have hb := h.bounds p (mem_insert_self _ _)
  simp only [InInterval, length] at hb
  omega

private theorem max_dot {f : Forest} (h : f.Proper) (a : ℕ) :
    Maximal a (a + (Forest.dot f).length) ((Forest.dot f).diagram a) ↔
    Maximal (a + 1) (a + 1 + f.length) (f.diagram (a + 1)) ∧
      ∀ z, f.Exposed (a + 1) z → z ≤ a + 1 := by
  let P := f.diagram (a + 1)
  let b := a + 1 + f.length
  have hb : a + (Forest.dot f).length = b := by simp [length, b]; omega
  have hf : IntervalStack (a + 1) b P := f.diagram_valid h (a + 1)
  have hf' := hf.mono (Subset.refl _) (show a ≤ a + 1 by omega) (le_refl b)
  rw [hb]
  change Maximal a b P ↔ Maximal (a + 1) b P ∧ ∀ z, f.Exposed (a + 1) z → z ≤ a + 1
  constructor
  · intro hm
    refine ⟨fun q hq he => hm q hq (he.mono (Subset.refl _) (by omega) le_rfl), ?_⟩
    intro z hz
    by_contra hh
    have hne : (a, z) ∉ P := fun he => (Nat.not_succ_le_self a) (hf.bounds _ he).1
    apply hm (a, z) hne
    apply (intervalStack_insert hne).2
    refine ⟨hf', ⟨le_rfl, by omega, hz.2.1⟩, fun q hq => ?_⟩
    rcases hz.2.2 q hq with hq' | hq'
    · exact Or.inl hq'
    · exact Or.inr (Or.inr (Or.inl ⟨(hf.bounds q hq).1, hq'⟩))
  · rintro ⟨hm, hex⟩ p hp he
    obtain ⟨-, ⟨hl, hr, hu⟩, hap⟩ := (intervalStack_insert hp).1 he
    by_cases heq : p.1 = a
    · have hfree : f.Exposed (a + 1) p.2 := by
        refine ⟨by omega, hu, fun q hq => ?_⟩
        have haq := hap q hq
        have hbq := (hf.bounds q hq).1
        unfold Apart at haq
        omega
      have := hex p.2 hfree
      omega
    · apply hm p hp
      exact (intervalStack_insert hp).2 ⟨hf, ⟨by omega, hr, hu⟩, hap⟩

private theorem max_arc {i f : Forest} (h : (Forest.arc i f).Proper) (a : ℕ) :
    Maximal a (a + (Forest.arc i f).length) ((Forest.arc i f).diagram a) ↔
    Maximal (a + 1) (a + 1 + i.length) (i.diagram (a + 1)) ∧
      Maximal (a + 2 + i.length) (a + 2 + i.length + f.length) (f.diagram (a + 2 + i.length)) := by
  let r := a + 1 + i.length
  let b := a + 2 + i.length + f.length
  let I := i.diagram (a + 1)
  let O := f.diagram (a + 2 + i.length)
  have hr : a + 2 + i.length = r + 1 := by dsimp [r]; omega
  have hb : a + (Forest.arc i f).length = b := by simp [length, b]; omega
  rw [hb]
  change Maximal a b (insert (a, r) (I ∪ O)) ↔ Maximal (a + 1) r I ∧ Maximal (a + 2 + i.length) b O
  rw [show a + 2 + i.length = r + 1 by exact hr]
  have hI : IntervalStack (a + 1) r I := i.diagram_valid h.2.1 (a + 1)
  have hO : IntervalStack (r + 1) b O := hr ▸ f.diagram_valid h.2.2 (a + 2 + i.length)
  have har : a + 1 < r := by have := h.1; dsimp [r]; omega
  have hrb : r < b := by dsimp [r, b]; omega
  have subInsI (q : Arc) (hq : InInterval (a + 1) r q) (hn : q ∉ I) :
      q ∉ insert (a, r) (I ∪ O) := by
    intro hm
    rw [mem_insert, mem_union] at hm
    rcases hm with rfl | hi | ho
    · simp only [InInterval] at hq; omega
    · exact hn hi
    · have hb := (hO.bounds _ ho).1
      simp [InInterval] at hq; omega
  have subInsO (q : Arc) (hq : InInterval (r + 1) b q) (hn : q ∉ O) :
      q ∉ insert (a, r) (I ∪ O) := by
    intro hm
    rw [mem_insert, mem_union] at hm
    rcases hm with rfl | hi | ho
    · simp only [InInterval] at hq; omega
    · have hb := (hI.bounds _ hi).2.2
      simp [InInterval] at hq; omega
    · exact hn ho
  constructor
  · intro hm
    constructor
    · intro q hq he
      apply hm q (subInsI q (he.bounds q (mem_insert_self _ _)) hq)
      have := intervalStack_parent har hrb he hO
      simpa only [insert_union, insert_comm] using this
    · intro q hq he
      apply hm q (subInsO q (he.bounds q (mem_insert_self _ _)) hq)
      have := intervalStack_parent har hrb hI he
      simpa only [union_insert, insert_comm] using this
  · rintro ⟨hmI, hmO⟩ p hp hstack
    obtain ⟨-, ⟨hpl, hpm, hpu⟩, hsep⟩ := (intervalStack_insert hp).1 hstack
    have ha := hsep (a, r) (mem_insert_self _ _)
    have h : (a + 1 ≤ p.1 ∧ p.2 < r) ∨ r + 1 ≤ p.1 := by
      simp only [Apart] at ha
      omega
    rcases h with ⟨hl, hu⟩ | hl
    · have hp' : p ∉ I := fun he => hp (mem_insert_of_mem (mem_union_left _ he))
      exact hmI p hp' ((intervalStack_insert hp').2 ⟨hI, ⟨hl, hpm, hu⟩,
        fun q hq => hsep q (mem_insert_of_mem (mem_union_left _ hq))⟩)
    · have hp' : p ∉ O := fun he => hp (mem_insert_of_mem (mem_union_right _ he))
      exact hmO p hp' ((intervalStack_insert hp').2 ⟨hO, ⟨hl, hpm, hpu⟩,
        fun q hq => hsep q (mem_insert_of_mem (mem_union_right _ hq))⟩)

/-- The outermost components contain no isolated vertices. -/
private def NoDots : Forest → Prop
  | nil => True
  | dot _ => False
  | arc _ f => f.NoDots

/-- Any isolated vertices at the outermost level form a single run of length at most two. -/
private def TopSat : Forest → Prop
  | nil => True
  | dot f => f.NoDots ∨ ∃ g, f = dot g ∧ g.NoDots
  | arc _ f => f.TopSat

/-- Every paired interval has a saturated interior. -/
private def InnerSat : Forest → Prop
  | nil => True
  | dot f => f.InnerSat
  | arc i f => (i.TopSat ∧ i.InnerSat) ∧ f.InnerSat

private def Sat (f : Forest) : Prop := f.TopSat ∧ f.InnerSat

private theorem noDots_iff {f : Forest} (h : f.Proper) (a : ℕ) :
    f.NoDots ↔ ∀ z, ¬ f.Exposed a z := by
  induction f generalizing a with
  | nil => simp only [NoDots, true_iff]; exact exposed_nil a
  | dot f =>
    simp only [NoDots, false_iff]
    intro hh
    exact hh a ((exposed_dot (f := f) h a a).2 (Or.inl rfl))
  | arc i f _ ih => simpa only [NoDots, exposed_arc h] using ih h.2.2 (a + 2 + i.length)

private theorem noDots_topSat {f : Forest} (h : f.NoDots) : f.TopSat := by
  induction f with
  | nil => trivial
  | dot _ => exact h.elim
  | arc _ _ _ ih => exact ih h

private theorem exposed_first_only {f : Forest} (h : f.Proper) (a : ℕ) :
    (∀ z, f.Exposed a z → z ≤ a) ↔ (Forest.dot f).TopSat := by
  cases f with
  | nil => simp [TopSat, NoDots, exposed_nil]
  | dot f =>
    have he : (Forest.dot (Forest.dot f)).TopSat ↔ f.NoDots := by simp [TopSat, NoDots]
    rw [he, noDots_iff (f := f) h (a + 1)]
    constructor
    · intro hm z hz
      have hb := (hm z ((exposed_dot (f := f) h a z).2 (Or.inr hz)))
      exact (Nat.not_succ_le_self a) (hz.1.trans hb)
    · intro hm z hz
      rcases (exposed_dot (f := f) h a z).1 hz with rfl | hz
      · exact le_rfl
      · exact (hm z hz).elim
  | arc i f =>
    have he : (Forest.dot (Forest.arc i f)).TopSat ↔ f.NoDots := by simp [TopSat, NoDots]
    rw [he]
    rw [noDots_iff h.2.2 (a + 2 + i.length)]
    constructor
    · intro hm z hz
      have hb := hm z ((exposed_arc h a z).2 hz)
      have hl := hz.1
      omega
    · intro hm z hz
      exact (hm z ((exposed_arc h a z).1 hz)).elim

private theorem topSat_dot_tail {f : Forest} (h : (Forest.dot f).TopSat) : f.TopSat := by
  rcases h with h | ⟨g, rfl, h⟩
  · exact noDots_topSat h
  · exact Or.inl h

private theorem max_iff_sat {f : Forest} (h : f.Proper) (a : ℕ) :
    Maximal a (a + f.length) (f.diagram a) ↔ f.Sat := by
  induction f generalizing a with
  | nil => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => max_nil a⟩
  | dot f ih =>
    rw [max_dot (f := f) h, ih h, exposed_first_only (f := f) h]
    constructor
    · exact fun ⟨hs, ht⟩ => ⟨ht, hs.2⟩
    · exact fun ⟨ht, hi⟩ => ⟨⟨topSat_dot_tail ht, hi⟩, ht⟩
  | arc i f ihi ihf =>
    rw [max_arc h, ihi h.2.1, ihf h.2.2]
    simp only [Sat, TopSat, InnerSat]
    tauto

end Forest

namespace Forest

private theorem first_of_arc {a : ℕ} {i f : Forest} (h : (Forest.arc i f).Proper) {r : ℕ} :
    (a, r) ∈ (Forest.arc i f).diagram a ↔ r = a + 1 + i.length := by
  simp only [diagram, mem_insert, Prod.mk.injEq, true_and, mem_union]
  constructor
  · rintro (hr | hi | hf)
    · exact hr
    · have := (i.diagram_valid h.2.1 (a + 1)).bounds (a, r) hi
      simp only [InInterval] at this
      omega
    · have := (f.diagram_valid h.2.2 (a + 2 + i.length)).bounds (a, r) hf
      simp only [InInterval] at this
      omega
  · exact Or.inl

private theorem first_of_dot {a : ℕ} {f : Forest} (h : f.Proper) (r : ℕ) :
    (a, r) ∉ (Forest.dot f).diagram a := by
  intro hm
  have := (f.diagram_valid h (a + 1)).bounds (a, r) hm
  simp only [InInterval] at this
  omega

private theorem filter_inside {a : ℕ} {i f : Forest} (h : (Forest.arc i f).Proper) :
    ((Forest.arc i f).diagram a).filter (fun p => p.2 < a + 1 + i.length) = i.diagram (a + 1) := by
  ext p
  simp only [mem_filter, diagram, mem_insert, mem_union]
  constructor
  · rintro ⟨rfl | hi | hf, hb⟩
    · simp at hb
    · exact hi
    · have hh := (f.diagram_valid h.2.2 (a + 2 + i.length)).bounds p hf
      simp only [InInterval] at hh
      omega
  · intro hi
    exact ⟨Or.inr (Or.inl hi), ((i.diagram_valid h.2.1 (a + 1)).bounds p hi).2.2⟩

private theorem filter_outside {a : ℕ} {i f : Forest} (h : (Forest.arc i f).Proper) :
    ((Forest.arc i f).diagram a).filter (fun p => a + 1 + i.length < p.1) =
      f.diagram (a + 2 + i.length) := by
  ext p
  simp only [mem_filter, diagram, mem_insert, mem_union]
  constructor
  · rintro ⟨rfl | hi | hf, hb⟩
    · simp at hb; omega
    · have hh := (i.diagram_valid h.2.1 (a + 1)).bounds p hi
      simp only [InInterval] at hh
      omega
    · exact hf
  · intro hf
    have hh := ((f.diagram_valid h.2.2 (a + 2 + i.length)).bounds p hf).1
    exact ⟨Or.inr (Or.inr hf), by omega⟩

private theorem diagram_inj {f g : Forest} (hf : f.Proper) (hg : g.Proper) (a : ℕ)
    (hl : f.length = g.length) (h : f.diagram a = g.diagram a) : f = g := by
  induction f generalizing a g with
  | nil => cases g <;> simp only [length] at hl ⊢ <;> omega
  | dot f ih =>
    cases g with
    | nil => simp only [length] at hl; omega
    | dot g =>
      simp only [length, diagram] at hl h
      exact congrArg Forest.dot (ih hf hg (a + 1) (by omega) h)
    | arc i g =>
      have he : (a, a + 1 + i.length) ∈ (Forest.arc i g).diagram a := mem_insert_self _ _
      exact False.elim (first_of_dot (f := f) hf _ (h.symm ▸ he))
  | arc i f ihi ihf =>
    cases g with
    | nil => simp only [length] at hl; omega
    | dot g =>
      have he : (a, a + 1 + i.length) ∈ (Forest.arc i f).diagram a := mem_insert_self _ _
      exact False.elim (first_of_dot (f := g) hg _ (h ▸ he))
    | arc j g =>
      have hroot : (a, a + 1 + i.length) ∈ (Forest.arc j g).diagram a :=
        h ▸ mem_insert_self _ _
      have hr := (first_of_arc hg).1 hroot
      have hlen : i.length = j.length := by omega
      have hi := filter_inside (a := a) hf
      rw [h, hlen, filter_inside hg] at hi
      have hout := filter_outside (a := a) hf
      rw [h, hlen, filter_outside hg] at hout
      have hfgl : f.length = g.length := by simp only [length] at hl; omega
      exact congrArg₂ Forest.arc (ihi hf.2.1 hg.2.1 (a + 1) hlen hi.symm)
        (ihf hf.2.2 hg.2.2 (a + 2 + j.length) hfgl hout.symm)

end Forest

/-! ### The original finite count -/

private abbrev Matching (n k : ℕ) := {P : Diagram //
  IntervalStack 0 n P ∧ Maximal 0 n P ∧ P.card = k}

private abbrev SaturatedForest (n k : ℕ) := {f : Forest //
  f.Proper ∧ f.Sat ∧ f.length = n ∧ f.arcs = k}

private noncomputable def equivalentMatching (n k : ℕ) : SaturatedForest n k ≃ Matching n k := by
  let toMatch (f : SaturatedForest n k) : Matching n k := ⟨f.val.diagram 0, by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Nat.zero_add, f.property.2.2.1] using Forest.diagram_valid f.property.1 0
    · simpa only [Nat.zero_add, f.property.2.2.1] using
        (Forest.max_iff_sat f.property.1 0).2 f.property.2.1
    · rw [Forest.diagram_card f.property.1, f.property.2.2.2]⟩
  refine Equiv.ofBijective toMatch ⟨?_, ?_⟩
  · intro f g h
    apply Subtype.ext
    exact Forest.diagram_inj f.property.1 g.property.1 0
      (f.property.2.2.1.trans g.property.2.2.1.symm) (congrArg Subtype.val h)
  · intro P
    have hp := P.property
    obtain ⟨f, hf, hl, hd⟩ := forest_exists n 0 P (by simpa only [Nat.zero_add] using hp.1)
    have hs : f.Sat := (f.max_iff_sat hf 0).1 (by simpa only [Nat.zero_add, hl, hd] using hp.2.1)
    have hk : f.arcs = k := by rw [← f.diagram_card hf 0, hd, hp.2.2]
    exact ⟨⟨f, hf, hs, hl, hk⟩, Subtype.ext hd⟩

private theorem cardinality_matching (n k : ℕ) :
    Nat.card (Matching n k) = saturatedCount 2 n k := by
  classical
  let s := (structures (fun _ _ : Unit => True) 1 (List.replicate n ())).filter
    fun P => (∀ a ∈ Finset.range n ×ˢ Finset.range n, a ∉ P →
      ¬ IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) (insert a P)) ∧ P.card = k
  have hs : ∀ P : Diagram, P ∈ s ↔ IntervalStack 0 n P ∧ Maximal 0 n P ∧ P.card = k := by
    intro P
    simp only [s, mem_filter, mem_structures, ← intervalStack_iff]
    constructor
    · rintro ⟨hv, hm, hk⟩
      refine ⟨hv, fun a ha h => ?_, hk⟩
      obtain ⟨-, h₁, h₂⟩ := h.bounds a (mem_insert_self _ _)
      exact hm a (by simp only [mem_product, mem_range]; omega) ha h
    · rintro ⟨hv, hm, hk⟩
      exact ⟨hv, fun a _ => hm a, hk⟩
  let e : Matching n k ≃ ↥s := Equiv.subtypeEquivRight fun p => (hs p).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

/-! ### Ordered vertex records and preorder words -/

namespace Forest

/-- Reading the disjoint outermost components: `none` is free, and `some` is an arc interior. -/
private def cells : Forest → List (Option Forest)
  | nil => []
  | dot f => none :: f.cells
  | arc i f => some i :: f.cells

private def ofCells : List (Option Forest) → Forest
  | [] => .nil
  | none :: l => .dot (ofCells l)
  | (some i) :: l => .arc i (ofCells l)

@[simp] private theorem cells_ofCells (l : List (Option Forest)) : (ofCells l).cells = l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ofCells, cells, ih]

@[simp] private theorem ofCells_cells (f : Forest) : ofCells f.cells = f := by
  induction f with
  | nil => rfl
  | dot f ih => simp [ofCells, cells, ih]
  | arc i f _ ih => simp [ofCells, cells, ih]

private def children : Forest → List Forest
  | nil => []
  | dot f => f.children
  | arc i f => i :: f.children

private theorem children_ofCells (l : List (Option Forest)) :
    (ofCells l).children = l.filterMap id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => exact ih
    | some i => exact congrArg (i :: ·) ih

private def dots : Forest → ℕ
  | nil => 0
  | dot f => f.dots + 1
  | arc _ f => f.dots

private theorem count_none (f : Forest) : f.cells.count none = f.dots := by
  induction f with
  | nil => rfl
  | dot f ih => simp [cells, dots, ih, Nat.add_comm]
  | arc i f _ ih => simp [cells, dots, ih]

private theorem length_cells (f : Forest) : f.cells.length = f.children.length + f.dots := by
  induction f with
  | nil => rfl
  | dot f ih => simp [cells, children, dots] at ih ⊢; omega
  | arc i f _ ih => simp [cells, children, dots] at ih ⊢; omega

private theorem length_zero {f : Forest} (h : f.length = 0) : f = .nil := by
  cases f <;> simp only [length] at h <;> first | rfl | omega

private def Good (f : Forest) : Prop := f.Proper ∧ f.Sat ∧ 0 < f.length

private theorem proper_inner_iff (f : Forest) :
    f.Proper ∧ f.InnerSat ↔ ∀ g ∈ f.children, g.Good := by
  induction f with
  | nil => simp [Proper, InnerSat, children]
  | dot f ih => exact ih
  | arc i f _ ih =>
    simp only [Proper, InnerSat, children, List.mem_cons]
    change (0 < i.length ∧ i.Proper ∧ f.Proper) ∧ (i.Sat ∧ f.InnerSat) ↔ _
    simp only [forall_eq_or_imp]
    rw [← ih]
    simp only [Good]
    tauto

private theorem cells_noDots {f : Forest} : f.NoDots ↔ f.cells = f.children.map some := by
  induction f with
  | nil => simp [NoDots, cells, children]
  | dot f =>
    simp only [NoDots, cells, children, false_iff]
    intro he
    cases h : f.children <;> simp [h] at he
  | arc i f _ ih => simpa [NoDots, cells, children] using ih

private theorem noDots_of_some (l : List Forest) : (ofCells (l.map some)).NoDots := by
  induction l with
  | nil => trivial
  | cons i l ih => exact ih

private theorem pattern_of_topSat {f : Forest} (h : f.TopSat) :
    ∃ left right : List Forest, ∃ s : ℕ, s ≤ 2 ∧ (s = 0 → left = []) ∧
      f.cells = left.map some ++ List.replicate s none ++ right.map some := by
  induction f with
  | nil => exact ⟨[], [], 0, by omega, fun _ => rfl, rfl⟩
  | dot f =>
    rcases h with h | ⟨g, rfl, h⟩
    · refine ⟨[], f.children, 1, by omega, by simp, ?_⟩
      simp only [cells, List.map_nil, List.nil_append, List.replicate_succ, List.replicate_zero,
        List.cons_append]
      rw [cells_noDots.1 h]
    · refine ⟨[], g.children, 2, le_rfl, by simp, ?_⟩
      simp only [cells, List.map_nil, List.nil_append, List.replicate_succ, List.replicate_zero,
        List.cons_append]
      rw [cells_noDots.1 h]
  | arc i f _ ih =>
    obtain ⟨l, r, s, hs, hl, he⟩ := ih h
    by_cases hz : s = 0
    · subst s
      obtain rfl := hl rfl
      refine ⟨[], i::r, 0, by omega, fun _ => rfl, ?_⟩
      simp [cells, he]
    · refine ⟨i::l, r, s, hs, fun he => (hz he).elim, ?_⟩
      simp [cells, he]

private theorem topSat_of_pattern (l r : List Forest) {s : ℕ} (hs : s ≤ 2) :
    (ofCells (l.map some ++ List.replicate s none ++ r.map some)).TopSat := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.nil_append]
      interval_cases s
      · exact noDots_topSat (noDots_of_some r)
      · exact Or.inl (noDots_of_some r)
      · exact Or.inr ⟨ofCells (r.map some), rfl, noDots_of_some r⟩
  | cons i l ih => exact ih

private theorem prefixSome (l r : List Forest) {s : ℕ} (hs : 0 < s) :
    ((l.map some ++ List.replicate s none ++ r.map some).takeWhile Option.isSome).length =
      l.length := by
  induction l with
  | nil => cases s with
    | zero => omega
    | succ s => rfl
  | cons i l ih =>
    change ((l.map some ++ List.replicate s none ++ r.map some).takeWhile
      Option.isSome).length + 1 = _
    rw [ih]
    rfl

end Forest

/-- The ordered children of one vertex with an optional run of one or two free positions. -/
private structure VertexCode where
  degree : ℕ
  dots : ℕ
  slot : ℕ
  deriving DecidableEq

private def VertexCode.Valid (v : VertexCode) : Prop :=
  v.dots ≤ 2 ∧ v.slot ≤ v.degree ∧ (v.dots = 0 → v.slot = 0 ∧ 0 < v.degree)

private instance (v : VertexCode) : Decidable v.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ (_ → _ ∧ _)))

namespace Forest

private def header (f : Forest) : VertexCode :=
  ⟨f.children.length, f.dots, if f.dots = 0 then 0 else (f.cells.takeWhile Option.isSome).length⟩

private def assemble (v : VertexCode) (children : List Forest) : Forest :=
  ofCells ((children.take v.slot).map some ++ List.replicate v.dots none ++
    (children.drop v.slot).map some)

private theorem pattern_children (l r : List Forest) (s : ℕ) :
    (ofCells (l.map some ++ List.replicate s none ++ r.map some)).children = l ++ r := by
  rw [children_ofCells]
  simp only [List.filterMap_append]
  have h : (List.replicate s (none : Option Forest)).filterMap id = [] := by
    induction s with
    | zero => rfl
    | succ s ih => exact ih
  simp

private theorem pattern_dots (l r : List Forest) (s : ℕ) :
    (ofCells (l.map some ++ List.replicate s none ++ r.map some)).dots = s := by
  rw [← count_none, cells_ofCells]
  have hc (xs : List Forest) : (xs.map some).count none = 0 := by
    rw [List.count_eq_zero_of_not_mem]
    simp
  simp [List.count_append, hc]

private theorem assemble_children (v : VertexCode) (cs : List Forest) :
    (assemble v cs).children = cs := by
  rw [assemble, pattern_children, List.take_append_drop]

private theorem assemble_header {v : VertexCode} (hv : v.Valid) (cs : List Forest)
    (hc : cs.length = v.degree) : (assemble v cs).header = v := by
  cases v with
  | mk d s a =>
    have has : a ≤ cs.length := hc ▸ hv.2.1
    have hdot := pattern_dots (cs.take a) (cs.drop a) s
    change (assemble ⟨d, s, a⟩ cs).dots = s at hdot
    simp only [header, assemble_children, hc, hdot, VertexCode.mk.injEq, true_and]
    by_cases h : s = 0
    · simpa only [h, ↓reduceIte] using (hv.2.2 h).1.symm
    · have hp := prefixSome (cs.take a) (cs.drop a) (s := s) (Nat.pos_of_ne_zero h)
      simpa only [h, ↓reduceIte, assemble, cells_ofCells, List.length_take,
        Nat.min_eq_left has] using hp

private theorem header_build {f : Forest} (h : f.TopSat) (hn : 0 < f.length) :
    f.header.Valid ∧ assemble f.header f.children = f := by
  obtain ⟨l, r, s, hs, hl, hcells⟩ := pattern_of_topSat h
  have hf : f = ofCells (l.map some ++ List.replicate s none ++ r.map some) := by
    rw [← hcells, ofCells_cells]
  have hc : f.children = l ++ r := by rw [hf, pattern_children]
  have hd : f.dots = s := by rw [hf, pattern_dots]
  have hp : f.header.slot = l.length := by
    by_cases hz : s = 0
    · simp [header, hd, hz, hl hz]
    · simp only [header, hd, hz, ↓reduceIte, hcells]
      exact prefixSome l r (Nat.pos_of_ne_zero hz)
  refine ⟨⟨show f.dots ≤ 2 from hd.symm ▸ hs, ?_, ?_⟩, ?_⟩
  · change f.header.slot ≤ f.children.length
    simp [hp, hc]
  · intro h0
    have hz : s = 0 := hd.symm.trans h0
    constructor
    · simp [hp, hl hz]
    · change 0 < f.children.length
      by_contra hh
      have he : l ++ r = [] := List.length_eq_zero_iff.1 (by rw [← hc]; omega)
      have hnil := List.append_eq_nil_iff.1 he
      have hfl : f = .nil := by simpa [hz, hnil.1, hnil.2, ofCells] using hf
      rw [hfl] at hn
      exact Nat.lt_irrefl _ hn
  · unfold assemble
    rw [hp, show f.header.dots = s from hd, hc, List.take_left, List.drop_left]
    exact hf.symm

private theorem assemble_good {v : VertexCode} (hv : v.Valid) {cs : List Forest}
    (hlen : cs.length = v.degree) (hc : ∀ f ∈ cs, f.Good) : (assemble v cs).Good := by
  let f := assemble v cs
  have hchildren : f.children = cs := assemble_children _ _
  have ⟨hp, hi⟩ := (proper_inner_iff f).2 (by simpa only [hchildren] using hc)
  have ht : f.TopSat := topSat_of_pattern _ _ hv.1
  refine ⟨hp, ⟨ht, hi⟩, ?_⟩
  by_contra hz
  change ¬ 0 < f.length at hz
  have hf := length_zero (f := f) (Nat.eq_zero_of_not_pos hz)
  have hh : f.header = v := assemble_header hv cs hlen
  have hd : v.dots = 0 := by rw [← hh, hf]; rfl
  have hr : v.degree = 0 := by rw [← hh, hf]; rfl
  have := (hv.2.2 hd).2
  omega

end Forest

namespace Forest

private def childCodes : Forest → List VertexCode
  | nil => []
  | dot f => childCodes f
  | arc i f => i.header :: (childCodes i ++ childCodes f)

private def word (f : Forest) : List VertexCode := f.header :: f.childCodes

private theorem childCodes_flatMap (f : Forest) : f.childCodes = f.children.flatMap word := by
  induction f with
  | nil => rfl
  | dot f ih => simpa only [childCodes, children] using ih
  | arc i f ihi ihf =>
    simp only [childCodes, children, List.flatMap_cons, word] at *
    rw [ihf]
    rfl

private theorem valid_childCodes {f : Forest} (hp : f.Proper) (hs : f.InnerSat) :
    ∀ c ∈ f.childCodes, c.Valid := by
  induction f with
  | nil => simp [childCodes]
  | dot f ih => exact ih hp hs
  | arc i f ihi ihf =>
    intro c hc
    simp only [childCodes, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hi | hf
    · exact (header_build hs.1.1 hp.1).1
    · exact ihi hp.2.1 hs.1.2 c hi
    · exact ihf hp.2.2 hs.2 c hf

private theorem valid_word {f : Forest} (h : f.Good) : ∀ c ∈ f.word, c.Valid := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact (header_build h.2.1.1 h.2.2).1
  · exact valid_childCodes h.1 h.2.1.2 _ hc

end Forest

private abbrev Word := List VertexCode
private def degreeSum (w : Word) : ℕ := (w.map VertexCode.degree).sum
private def dotSum (w : Word) : ℕ := (w.map VertexCode.dots).sum

private theorem degreeSum_append (w v : Word) : degreeSum (w ++ v) = degreeSum w + degreeSum v := by
  simp [degreeSum]

private theorem dotSum_append (w v : Word) : dotSum (w ++ v) = dotSum w + dotSum v := by
  simp [dotSum]

private theorem word_statistics (f : Forest) :
    f.word.length = f.arcs + 1 ∧ degreeSum f.word = f.arcs ∧
      2 * f.arcs + dotSum f.word = f.length := by
  induction f with
  | nil => decide
  | dot f ih =>
    simp only [Forest.word, Forest.childCodes, Forest.header, Forest.children, Forest.dots,
      Forest.arcs, Forest.length,
      List.length_cons, degreeSum, dotSum, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | arc i f ihi ihf =>
    simp only [Forest.word, Forest.childCodes, Forest.header, Forest.children, Forest.dots,
      Forest.arcs, Forest.length,
      List.length_cons, List.length_append, degreeSum, dotSum,
      List.map_cons, List.map_append, List.sum_append, List.sum_cons] at ihi ihf ⊢
    omega

private def consume (c : VertexCode) (s : List Forest) : Option (List Forest) :=
  if c.degree ≤ s.length then
    some (Forest.assemble c (s.take c.degree) :: s.drop c.degree)
  else none

/-- Decode a preorder word right-to-left: each vertex takes its indicated number of children. -/
private def parse (w : Word) (s : List Forest) : Option (List Forest) :=
  match w with
  | [] => some s
  | c :: w => (parse w s).bind (consume c)

private theorem parse_append (w v : Word) (s : List Forest) :
    parse (w ++ v) s = (parse v s).bind (parse w) := by
  induction w with
  | nil => cases h : parse v s <;> simp [parse, h]
  | cons c w ih => simp [parse, ih, Option.bind_assoc]

private theorem consume_header {f : Forest} (h : f.Good) (s : List Forest) :
    consume f.header (f.children ++ s) = some (f :: s) := by
  have hd : f.header.degree = f.children.length := rfl
  have he := (Forest.header_build h.2.1.1 h.2.2).2
  simp only [consume, hd, List.length_append, Nat.le_add_right, ↓reduceIte,
    List.take_left, List.drop_left]
  rw [he]

private theorem parse_children {f : Forest} (hp : f.Proper) (hi : f.InnerSat) (s : List Forest) :
    parse f.childCodes s = some (f.children ++ s) := by
  induction f generalizing s with
  | nil => rfl
  | dot f ih => exact ih hp hi s
  | arc i f ihi ihf =>
    simp only [Forest.childCodes, parse, parse_append, ihf hp.2.2 hi.2, Option.bind_some,
      ihi hp.2.1 hi.1.2, Forest.children, List.cons_append]
    exact consume_header ⟨hp.2.1, hi.1, hp.1⟩ (f.children ++ s)

private theorem parse_word {f : Forest} (h : f.Good) (s : List Forest) :
    parse f.word s = some (f :: s) := by
  simp only [Forest.word, parse, parse_children h.1 h.2.1.2, Option.bind_some]
  exact consume_header h s

private def SuffixOK (w : Word) : Prop :=
  ∀ t < w.length, degreeSum (w.drop t) < (w.drop t).length

private def PrefixOK (w : Word) : Prop :=
  ∀ t < w.length, t ≤ degreeSum (w.take t)

private theorem prefix_iff_suffix {w : Word} (hw : degreeSum w + 1 = w.length) :
    PrefixOK w ↔ SuffixOK w := by
  unfold PrefixOK SuffixOK
  have hl (t : ℕ) : degreeSum (w.take t) + degreeSum (w.drop t) = degreeSum w := by
    rw [← degreeSum_append, List.take_append_drop]
  constructor <;> intro h t ht
  · have := h t ht
    have := hl t
    simp only [List.length_drop]
    omega
  · have ht' := h t ht
    have := hl t
    simp only [List.length_drop] at ht'
    omega

private theorem parse_lengths {w : Word} {s : List Forest} (hp : parse w [] = some s) :
    SuffixOK w ∧ s.length + degreeSum w = w.length := by
  induction w generalizing s with
  | nil => simp [parse] at hp; subst s; simp [degreeSum, SuffixOK]
  | cons c w ih =>
    cases hw : parse w [] with
    | none => simp [parse, hw] at hp
    | some r =>
      have ⟨hok, hlen⟩ := ih hw
      have hcons : consume c r = some s := by simpa [parse, hw] using hp
      by_cases hc : c.degree ≤ r.length
      · simp only [consume, hc, ↓reduceIte, Option.some.injEq] at hcons
        subst s
        refine ⟨?_, ?_⟩
        · rintro (_ | t) ht
          · simp only [List.drop_zero, List.length_cons, degreeSum, List.map_cons,
              List.sum_cons] at *
            omega
          · exact hok t (by simp only [List.length_cons] at ht; omega)
        · simp only [List.length_cons, List.length_drop, degreeSum, List.map_cons, List.sum_cons]
          unfold degreeSum at hlen
          omega
      · simp [consume, hc] at hcons

private theorem parse_exists {w : Word} (hw : SuffixOK w) : ∃ s, parse w [] = some s := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c w ih =>
    have hw' : SuffixOK w := fun t ht => hw (t + 1) (by simp; omega)
    obtain ⟨r, hr⟩ := ih hw'
    have hlen := (parse_lengths hr).2
    have hd := hw 0 (by simp)
    simp only [List.drop_zero, List.length_cons, degreeSum, List.map_cons, List.sum_cons] at hd
    unfold degreeSum at hlen
    have hc : c.degree ≤ r.length := by omega
    exact ⟨Forest.assemble c (r.take c.degree) :: r.drop c.degree, by simp [parse, hr, consume, hc]⟩

private theorem parse_recovers {w : Word} {s : List Forest} (hp : parse w [] = some s)
    (hv : ∀ c ∈ w, c.Valid) : (∀ f ∈ s, f.Good) ∧ s.flatMap Forest.word = w := by
  induction w generalizing s with
  | nil => simp [parse] at hp; subst s; simp
  | cons c w ih =>
    cases hr : parse w [] with
    | none => simp [parse, hr] at hp
    | some r =>
      have ⟨hgood, hword⟩ := ih hr (fun d hd => hv d (List.mem_cons_of_mem _ hd))
      have hcons : consume c r = some s := by simpa [parse, hr] using hp
      by_cases hc : c.degree ≤ r.length
      · simp only [consume, hc, ↓reduceIte, Option.some.injEq] at hcons
        subst s
        have hCode := hv c List.mem_cons_self
        have hl : (r.take c.degree).length = c.degree := by simp [Nat.min_eq_left hc]
        have hchild := Forest.assemble_children c (r.take c.degree)
        have hheader := Forest.assemble_header hCode (r.take c.degree) hl
        constructor
        · intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact Forest.assemble_good hCode hl (fun g hg => hgood g (List.mem_of_mem_take hg))
          · exact hgood f (List.mem_of_mem_drop hf)
        · simp only [List.flatMap_cons, Forest.word, Forest.childCodes_flatMap, hchild, hheader,
            List.cons_append]
          congr 1
          rw [← List.flatMap_append, List.take_append_drop, hword]
      · simp [consume, hc] at hcons

private def WordSpec (k u : ℕ) (w : Word) : Prop :=
  w.length = k + 1 ∧ degreeSum w = k ∧ dotSum w = u ∧ ∀ c ∈ w, c.Valid

private abbrev RawWords (k u : ℕ) := {w : Word // WordSpec k u w}
private abbrev GoodWords (k u : ℕ) := {w : Word // WordSpec k u w ∧ PrefixOK w}

private noncomputable def forestWords (n k : ℕ) (hn : 0 < n) (hfit : 2 * k ≤ n) :
    SaturatedForest n k ≃ GoodWords k (n - 2 * k) := by
  let map : SaturatedForest n k → GoodWords k (n - 2 * k) := fun f => by
    obtain ⟨hp, hs, hl, hk⟩ := f.property
    have hg : f.val.Good := ⟨hp, hs, hl.symm ▸ hn⟩
    obtain ⟨hWL, hWD, hWFree⟩ := word_statistics f.val
    refine ⟨f.val.word,
      ⟨hWL.trans (congrArg (· + 1) hk), hWD.trans hk, by omega, Forest.valid_word hg⟩, ?_⟩
    have hstat : degreeSum f.val.word + 1 = f.val.word.length := hWL.symm ▸ congrArg (·+1) hWD
    exact (prefix_iff_suffix hstat).2 (parse_lengths (parse_word hg [])).1
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro f g h
    have he : f.val.word = g.val.word := congrArg Subtype.val h
    have hf : f.val.Good := ⟨f.property.1, f.property.2.1, f.property.2.2.1.symm ▸ hn⟩
    have hg : g.val.Good := ⟨g.property.1, g.property.2.1, g.property.2.2.1.symm ▸ hn⟩
    have hpf := parse_word hf []
    rw [he, parse_word hg []] at hpf
    exact Subtype.ext (List.cons.inj (Option.some.inj hpf)).1.symm
  · intro w
    have ⟨⟨hL, hD, hU, hV⟩, hgood⟩ := w.property
    have hstat : degreeSum w.val + 1 = w.val.length := by rw [hD, hL]
    obtain ⟨s, hs⟩ := parse_exists ((prefix_iff_suffix hstat).1 hgood)
    have hS := (parse_lengths hs).2
    obtain ⟨hG, hW⟩ := parse_recovers hs hV
    have hlen : s.length = 1 := by omega
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hfg : f.Good := hG f (by simp)
    have hw : f.word = w.val := by simpa using hW
    obtain ⟨hWL, hWD, hWF⟩ := word_statistics f
    rw [hw, hD] at hWD
    rw [hw, hU] at hWF
    have hfl : f.length = n := by omega
    exact ⟨⟨f, hfg.1, hfg.2.1, hfl, hWD.symm⟩, Subtype.ext hw⟩

/-! ### Rotating the preorder words -/

private theorem rotate_spec {k u : ℕ} {w : Word} (h : WordSpec k u w) (i : ℕ) :
    WordSpec k u (w.rotate i) := by
  obtain ⟨hl, hd, hu, hv⟩ := h
  have hp := w.rotate_perm i
  exact ⟨hp.length_eq.trans hl, (hp.map VertexCode.degree).sum_eq.trans hd,
    (hp.map VertexCode.dots).sum_eq.trans hu, fun c hc => hv c (hp.mem_iff.1 hc)⟩

private theorem unique_good_shift {k u : ℕ} {w : Word} (h : WordSpec k u w) :
    ∃! i : Fin (k + 1), PrefixOK (w.rotate i.val) := by
  let delta (v : VertexCode) : ℤ := (v.degree : ℤ) - 1
  have hs (x : Word) : (x.map delta).sum = (degreeSum x : ℤ) - x.length := by
    induction x with
    | nil => rfl
    | cons x xs ih => simp [delta, degreeSum] at ih ⊢; omega
  have htotal : (w.map delta).sum = -1 := by
    rw [hs, h.1, h.2.1]
    omega
  obtain ⟨i, hi, hu⟩ := MetaMathlibExt.raney_cycle_lemma_sum_neg_one_general (w.map delta) htotal
  have he (j : ℕ) : PrefixOK (w.rotate j) ↔
      ∀ t < (w.map delta).length, 0 ≤ (((w.map delta).rotate j).take t).sum := by
    unfold PrefixOK
    have heq (t : ℕ) : (((w.map delta).rotate j).take t).sum =
        (degreeSum ((w.rotate j).take t) : ℤ) - ((w.rotate j).take t).length := by
      rw [← List.map_rotate, ← List.map_take, hs]
    simp only [List.length_rotate, List.length_map, heq, List.length_take]
    constructor <;> intro H t ht <;> have := H t ht <;> omega
  have hl : (w.map delta).length = k + 1 := by simpa only [List.length_map] using h.1
  refine ⟨Fin.cast hl i, (he _).2 hi, ?_⟩
  intro j hj
  have hj' := hu (Fin.cast hl.symm j) ((he _).1 hj)
  exact Fin.ext (congrArg (fun t : Fin (w.map delta).length => t.val) hj')

private theorem rotate_unrotate {k u : ℕ} {w : Word} (hw : WordSpec k u w) (i : Fin (k + 1)) :
    (w.rotate (k + 1 - i.val)).rotate i.val = w := by
  rw [List.rotate_rotate, Nat.sub_add_cancel i.isLt.le, ← hw.1, List.rotate_length]

private theorem unrotate_rotate {k u : ℕ} {w : Word} (hw : WordSpec k u w) (i : Fin (k + 1)) :
    (w.rotate i.val).rotate (k + 1 - i.val) = w := by
  rw [List.rotate_rotate, Nat.add_sub_cancel' i.isLt.le, ← hw.1, List.rotate_length]

private noncomputable def rotationEquiv (k u : ℕ) : Fin (k + 1) × GoodWords k u ≃ RawWords k u := by
  let map : Fin (k + 1) × GoodWords k u → RawWords k u := fun p =>
    ⟨p.2.val.rotate (k + 1 - p.1.val), rotate_spec p.2.property.1 _⟩
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · rintro ⟨i, w⟩ ⟨j, v⟩ h
    have he := congrArg Subtype.val h
    change w.val.rotate (k + 1 - i.val) = v.val.rotate (k + 1 - j.val) at he
    let r := w.val.rotate (k + 1 - i.val)
    have hr : WordSpec k u r := rotate_spec w.property.1 _
    have hw : r.rotate i.val = w.val := rotate_unrotate w.property.1 i
    have hv : r.rotate j.val = v.val := by
      change (w.val.rotate (k + 1 - i.val)).rotate j.val = v.val
      rw [he, rotate_unrotate v.property.1 j]
    obtain ⟨a, _, ha⟩ := unique_good_shift hr
    have hpi : PrefixOK (r.rotate i.val) := by rw [hw]; exact w.property.2
    have hpj : PrefixOK (r.rotate j.val) := by rw [hv]; exact v.property.2
    have hij := (ha i hpi).trans (ha j hpj).symm
    refine Prod.ext hij (Subtype.ext ?_)
    calc
      w.val = r.rotate i.val := hw.symm
      _ = r.rotate j.val := by rw [hij]
      _ = v.val := hv
  · intro w
    obtain ⟨i, hi, _⟩ := unique_good_shift w.property
    refine ⟨(i, ⟨w.val.rotate i.val, rotate_spec w.property _, hi⟩), Subtype.ext ?_⟩
    exact unrotate_rotate w.property i

private theorem cardinality_rotate (k u : ℕ) :
    (k + 1) * Nat.card (GoodWords k u) = Nat.card (RawWords k u) := by
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_congr (rotationEquiv k u)

/-! ### Counting the unrestricted words -/

-- One mandatory entry for every vertex, and a second entry if it has a free run.
private def slots {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Bool) :=
  (univ ×ˢ {false}) ∪ (S ×ˢ {true})

private theorem mem_slots {N : ℕ} {S : Finset (Fin N)} {i : Fin N} {b : Bool} :
    (i, b) ∈ slots S ↔ b = false ∨ i ∈ S ∧ b = true := by
  simp [slots]

private theorem card_slots {N : ℕ} (S : Finset (Fin N)) : (slots S).card = N + S.card := by
  have hd : Disjoint ((univ : Finset (Fin N)) ×ˢ ({false} : Finset Bool)) (S ×ˢ {true}) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, b⟩ h₁ h₂
    simp at h₁ h₂
    simp_all
  rw [slots, card_union_of_disjoint hd]
  simp

private abbrev Packing (N : ℕ) := Σ _ : ℕ, Σ _ : Finset (Fin N),
  Finset (Fin N) × ((Fin N × Bool) →₀ ℕ)

private def packings (k u : ℕ) : Finset (Packing (k + 1)) :=
  (Icc 1 (k + 1)).sigma fun t =>
    if t ≤ u then (univ.powersetCard t).sigma fun S =>
      S.powersetCard (u - t) ×ˢ (slots S).finsuppAntidiag (t - 1)
    else ∅

private theorem mem_packings {k u : ℕ} {d : Packing (k + 1)} : d ∈ packings k u ↔
    1 ≤ d.1 ∧ d.1 ≤ k + 1 ∧ d.1 ≤ u ∧ d.2.1.card = d.1 ∧ d.2.2.1 ⊆ d.2.1 ∧
      d.2.2.1.card = u - d.1 ∧ (∑ j ∈ slots d.2.1, d.2.2.2 j) = d.1 - 1 ∧
      d.2.2.2.support ⊆ slots d.2.1 := by
  simp only [packings, mem_sigma, mem_Icc]
  by_cases h : d.1 ≤ u <;>
    simp [h, mem_sigma, mem_product, mem_powersetCard, mem_finsuppAntidiag, and_assoc]

private def fill {N : ℕ} (d : Packing N) (i : Fin N) : VertexCode :=
  ⟨d.2.2.2 (i, false) + d.2.2.2 (i, true) + (if i ∈ d.2.1 then 0 else 1),
    (if i ∈ d.2.1 then 1 else 0) + (if i ∈ d.2.2.1 then 1 else 0),
    if i ∈ d.2.1 then d.2.2.2 (i, false) else 0⟩

private theorem right_zero {N : ℕ} {S : Finset (Fin N)} {f : (Fin N × Bool) →₀ ℕ}
    (h : f.support ⊆ slots S) {i : Fin N} (hi : i ∉ S) : f (i, true) = 0 := by
  apply Finsupp.notMem_support_iff.1
  intro hm
  exact hi ((mem_slots.1 (h hm)).resolve_left (by decide)).1

private theorem sum_slots {N : ℕ} {S : Finset (Fin N)} {f : (Fin N × Bool) →₀ ℕ}
    (h : f.support ⊆ slots S) :
    ∑ i : Fin N, (f (i, false) + f (i, true)) = ∑ j ∈ slots S, f j := by
  have hsum : (∑ j ∈ slots S, f j) = ∑ j : Fin N × Bool, f j := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact Finsupp.notMem_support_iff.1 (fun hj' => hj (h hj'))
  rw [hsum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [add_comm]

private theorem sum_members {N : ℕ} (S : Finset (Fin N)) :
    (∑ i : Fin N, if i ∈ S then 1 else 0) = S.card := by
  rw [← Finset.sum_filter]
  simp

private theorem sum_nonmembers {N : ℕ} (S : Finset (Fin N)) :
    (∑ i : Fin N, if i ∈ S then 0 else 1) = N - S.card := by
  simpa [Finset.mem_compl, ite_not, card_compl] using sum_members Sᶜ

private theorem degreeSum_ofFn {N : ℕ} (x : Fin N → VertexCode) :
    degreeSum (List.ofFn x) = ∑ i, (x i).degree := by
  rw [degreeSum, List.map_ofFn, Fin.sum_ofFn]
  rfl

private theorem dotSum_ofFn {N : ℕ} (x : Fin N → VertexCode) :
    dotSum (List.ofFn x) = ∑ i, (x i).dots := by
  rw [dotSum, List.map_ofFn, Fin.sum_ofFn]
  rfl

private theorem fill_dotSum {N : ℕ} (d : Packing N) :
    dotSum (List.ofFn (fill d)) = d.2.1.card + d.2.2.1.card := by
  rw [dotSum_ofFn]
  simp only [fill, sum_add_distrib, sum_members]

private theorem fill_degreeSum {N : ℕ} (d : Packing N) (hs : d.2.2.2.support ⊆ slots d.2.1) :
    degreeSum (List.ofFn (fill d)) = (∑ j ∈ slots d.2.1, d.2.2.2 j) + (N - d.2.1.card) := by
  rw [degreeSum_ofFn]
  change ∑ i, (_ + (if i ∈ d.2.1 then 0 else 1)) = _
  rw [sum_add_distrib, sum_nonmembers, sum_slots hs]

private theorem fill_spec {k u : ℕ} {d : Packing (k + 1)} (h : d ∈ packings k u) :
    WordSpec k u (List.ofFn (fill d)) := by
  obtain ⟨ht, htk, htu, hS, hD, hDt, hf, hs⟩ := mem_packings.1 h
  refine ⟨List.length_ofFn, ?_, ?_, ?_⟩
  · rw [fill_degreeSum d hs, hf, hS]
    omega
  · rw [fill_dotSum, hS, hDt]
    omega
  · intro c hc
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hc
    by_cases h₁ : i ∈ d.2.1
    · by_cases h₂ : i ∈ d.2.2.1 <;> simp [fill, VertexCode.Valid, h₁, h₂]
    · have h₂ : i ∉ d.2.2.1 := fun hi => h₁ (hD hi)
      simp [fill, VertexCode.Valid, h₁, h₂]

private def ones {N : ℕ} (x : Fin N → VertexCode) : Finset (Fin N) :=
  univ.filter fun i => 0 < (x i).dots

private def twos {N : ℕ} (x : Fin N → VertexCode) : Finset (Fin N) :=
  univ.filter fun i => (x i).dots = 2

private def leftValue (c : VertexCode) : ℕ := if c.dots = 0 then c.degree - 1 else c.slot
private def rightValue (c : VertexCode) : ℕ := if c.dots = 0 then 0 else c.degree - c.slot

private theorem extract_ones {N : ℕ} {d : Packing N} (hD : d.2.2.1 ⊆ d.2.1) :
    ones (fill d) = d.2.1 := by
  ext i
  have hh : i ∈ d.2.2.1 → i ∈ d.2.1 := fun hi => hD hi
  simp only [ones, mem_filter_univ]
  by_cases h₁ : i ∈ d.2.1 <;> by_cases h₂ : i ∈ d.2.2.1 <;>
    first | exact (h₁ (hh h₂)).elim | simp [fill, h₁, h₂]

private theorem extract_twos {N : ℕ} {d : Packing N} (hD : d.2.2.1 ⊆ d.2.1) :
    twos (fill d) = d.2.2.1 := by
  ext i
  have hh : i ∈ d.2.2.1 → i ∈ d.2.1 := fun hi => hD hi
  simp only [twos, mem_filter_univ]
  by_cases h₁ : i ∈ d.2.1 <;> by_cases h₂ : i ∈ d.2.2.1 <;>
    first | exact (h₁ (hh h₂)).elim | simp [fill, h₁, h₂]

private theorem extract_excess {N : ℕ} {d : Packing N} (hD : d.2.2.1 ⊆ d.2.1)
    (hF : d.2.2.2.support ⊆ slots d.2.1) (i : Fin N) (b : Bool) :
    (if b then rightValue (fill d i) else leftValue (fill d i)) = d.2.2.2 (i, b) := by
  have hh : i ∈ d.2.2.1 → i ∈ d.2.1 := fun hi => hD hi
  by_cases h₁ : i ∈ d.2.1
  · cases b <;> by_cases h₂ : i ∈ d.2.2.1 <;> simp [fill, leftValue, rightValue, h₁, h₂]
  · have h₂ : i ∉ d.2.2.1 := fun h => h₁ (hh h)
    have hz := right_zero hF h₁
    cases b <;> simp [fill, leftValue, rightValue, h₁, h₂, hz]

private theorem pack_injective {k u : ℕ} {d e : Packing (k + 1)}
    (hd : d ∈ packings k u) (he : e ∈ packings k u) (hf : fill d = fill e) : d = e := by
  obtain ⟨dt, dle, du, dS, dD, dDt, df, ds⟩ := mem_packings.1 hd
  obtain ⟨et, ele, eu, eS, eD, eDt, ef, es⟩ := mem_packings.1 he
  have hS : d.2.1 = e.2.1 :=
    (extract_ones dD).symm.trans ((congrArg ones hf).trans (extract_ones eD))
  have hD : d.2.2.1 = e.2.2.1 :=
    (extract_twos dD).symm.trans ((congrArg twos hf).trans (extract_twos eD))
  have ht : d.1 = e.1 := dS.symm.trans ((congrArg Finset.card hS).trans eS)
  have hG : d.2.2.2 = e.2.2.2 := by
    ext ⟨i, b⟩
    rw [← extract_excess dD ds i b, ← extract_excess eD es i b, hf]
  rcases d with ⟨t, S, D, g⟩
  rcases e with ⟨t', S', D', g'⟩
  dsimp only at hS hD ht hG
  subst t' S' D' g'
  rfl

private theorem recover_packing {k u : ℕ} {w : Word} (hw : WordSpec k u w) :
    ∃ d ∈ packings k u, List.ofFn (fill d) = w := by
  obtain ⟨hL, hD, hU, hvalid⟩ := hw
  let x (i : Fin (k + 1)) := w.get (Fin.cast hL.symm i)
  have he : List.ofFn x = w := by
    apply List.ext_getElem
    · exact List.length_ofFn.trans hL.symm
    · intro i hi hi'; rw [List.getElem_ofFn]; rfl
  have hv (i : Fin (k + 1)) : (x i).Valid := hvalid _ (List.get_mem _ _)
  let S := ones x
  let D := twos x
  let f : (Fin (k + 1) × Bool) →₀ ℕ := Finsupp.equivFunOnFinite.symm
    fun ib => if ib.2 then rightValue (x ib.1) else leftValue (x ib.1)
  let d : Packing (k + 1) := ⟨S.card, S, D, f⟩
  have hsub : D ⊆ S := by
    intro i hi
    simp only [D, S, ones, twos, mem_filter_univ] at hi ⊢
    omega
  have hsup : f.support ⊆ slots S := by
    rintro ⟨i, b⟩ hm
    cases b with
    | false => exact mem_slots.2 (Or.inl rfl)
    | true =>
      apply mem_slots.2
      refine Or.inr ⟨?_, rfl⟩
      have hh := Finsupp.mem_support_iff.1 hm
      change rightValue (x i) ≠ 0 at hh
      simp only [S, ones, mem_filter_univ]
      unfold rightValue at hh
      split_ifs at hh <;> omega
  have hx : fill d = x := by
    funext i
    obtain ⟨hs, ha, hz⟩ := hv i
    change VertexCode.mk (leftValue (x i) + rightValue (x i) + (if i ∈ S then 0 else 1))
      ((if i ∈ S then 1 else 0) + (if i ∈ D then 1 else 0))
      (if i ∈ S then leftValue (x i) else 0) = x i
    have he (c : VertexCode) : VertexCode.mk c.degree c.dots c.slot = c := by cases c; rfl
    rw [← he (x i), VertexCode.mk.injEq]
    simp only [S, D, ones, twos, mem_filter_univ, leftValue, rightValue]
    split_ifs <;> first | simpa using hz (by assumption) | omega
  have hf : List.ofFn (fill d) = w := (congrArg List.ofFn hx).trans he
  have hdot := fill_dotSum d
  have hdeg := fill_degreeSum d hsup
  rw [hf, hU] at hdot
  rw [hf, hD] at hdeg
  change u = S.card + D.card at hdot
  change k = (∑ j ∈ slots S, f j) + (k + 1 - S.card) at hdeg
  have hcard : S.card ≤ k + 1 := by simpa using card_le_univ S
  refine ⟨d, mem_packings.2 ?_, hf⟩
  dsimp only [d]
  exact ⟨by omega, hcard, by omega, rfl, hsub, by omega, by omega, hsup⟩

private noncomputable def packEquiv (k u : ℕ) : ↥(packings k u) ≃ RawWords k u := by
  let map (d : ↥(packings k u)) : RawWords k u := ⟨List.ofFn (fill d.val), fill_spec d.property⟩
  refine Equiv.ofBijective map ⟨?_, ?_⟩
  · intro d e h
    apply Subtype.ext
    apply pack_injective d.property e.property
    exact List.ofFn_inj.1 (congrArg Subtype.val h)
  · intro w
    obtain ⟨d, hd, he⟩ := recover_packing w.property
    exact ⟨⟨d, hd⟩, Subtype.ext he⟩

private theorem intChoose_of_le {u t : ℕ} (h : t ≤ u) :
    intChoose t ((u : ℤ) - t) = t.choose (u - t) := by
  have hh : (0 : ℤ) ≤ (u : ℤ) - t := by omega
  unfold intChoose
  rw [ite_eq_left hh]
  congr 1
  omega

private theorem intChoose_of_lt {u t : ℕ} (h : u < t) : intChoose t ((u : ℤ) - t) = 0 := by
  have hh : ¬ (0 : ℤ) ≤ (u : ℤ) - t := by omega
  rw [intChoose, ite_eq_right hh]

private theorem cardinality_raw (k u : ℕ) : Nat.card (RawWords k u) =
    ∑ t ∈ Icc 1 (k + 1),
      (k + 1).choose t * (2 * t + k - 1).choose (t - 1) * intChoose t ((u : ℤ) - t) := by
  classical
  rw [← Nat.card_congr (packEquiv k u), Nat.card_eq_fintype_card, Fintype.card_coe,
    packings, card_sigma]
  apply sum_congr rfl
  intro t ht
  have ht₁ := (mem_Icc.1 ht).1
  by_cases hu : t ≤ u
  · rw [ite_eq_left hu, card_sigma, intChoose_of_le hu]
    have h : ∀ S ∈ (univ : Finset (Fin (k + 1))).powersetCard t,
        (S.powersetCard (u - t) ×ˢ (slots S).finsuppAntidiag (t - 1)).card =
          t.choose (u - t) * (2 * t + k - 1).choose (t - 1) := by
      intro S hS
      have hts := (mem_powersetCard.1 hS).2
      rw [card_product, card_powersetCard, card_finsuppAntidiag_nat_eq_choose, card_slots, hts]
      congr 2
      omega
    refine (sum_const_nat h).trans ?_
    simp only [card_powersetCard, card_univ, Fintype.card_fin]
    ac_rfl
  · rw [ite_eq_right hu, card_empty, intChoose_of_lt (by omega), mul_zero]

private theorem saturatedCount_eq_binomial {n k : ℕ} (hn : 0 < n) :
    (saturatedCount 2 n k : ℚ) = saturatedFormulaTwo n k := by
  by_cases h : 2 * k ≤ n
  · have hcount : (k + 1) * saturatedCount 2 n k =
        ∑ t ∈ Icc 1 (k + 1), (k + 1).choose t * (2 * t + k - 1).choose (t - 1) *
          intChoose t ((n : ℤ) - 2 * k - t) := by
      rw [← cardinality_matching, ← Nat.card_congr (equivalentMatching n k),
        Nat.card_congr (forestWords n k hn h), cardinality_rotate, cardinality_raw]
      apply sum_congr rfl
      intro t ht
      rw [show ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * k by omega]
    have hQ : ((k : ℚ) + 1) * (saturatedCount 2 n k : ℚ) =
        ∑ t ∈ Icc 1 (k + 1), (((k + 1).choose t * (2 * t + k - 1).choose (t - 1) *
          intChoose t ((n : ℤ) - 2 * k - t) : ℕ) : ℚ) := by exact_mod_cast hcount
    unfold saturatedFormulaTwo
    rw [← hQ]
    have hd : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  · have hempty : IsEmpty (SaturatedForest n k) := ⟨fun f => by
      have hw := (word_statistics f.val).2.2
      rw [f.property.2.2.1, f.property.2.2.2] at hw
      omega⟩
    let _ := hempty
    have hz : saturatedCount 2 n k = 0 := by
      rw [← cardinality_matching, ← Nat.card_congr (equivalentMatching n k)]
      exact Nat.card_of_isEmpty
    rw [hz, Nat.cast_zero, saturatedFormulaTwo]
    have hz' : (∑ t ∈ Icc 1 (k + 1), (((k + 1).choose t * (2 * t + k - 1).choose (t - 1) *
        intChoose t ((n : ℤ) - 2 * k - t) : ℕ) : ℚ)) = 0 := by
      apply sum_eq_zero
      intro t ht
      have hb : ¬ (0 : ℤ) ≤ (n : ℤ) - 2 * k - t := by omega
      rw [intChoose, ite_eq_right hb, mul_zero, Nat.cast_zero]
    rw [hz', mul_zero]

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

namespace WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **Enumeration of saturated 2-regular simple stacks by binomial sums.** For natural numbers
`n` and `k` with $n \ge 1$, the number of saturated 2-regular simple stacks on $[n]$ with $k$ arcs
is

$$R_s(n, k; 2) = \frac{1}{k+1}\sum_{t=1}^{k+1}\binom{k+1}{t}\binom{2t+k-1}{t-1}
\binom{t}{n-2k-t},$$

with $\binom{t}{n-2k-t} = 0$ when $n - 2k - t < 0$.

Source: [Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks* (Corollary 1, equation (3.4), p. 12)][guo2023semibijective]. -/
theorem saturatedCount_two_eq_saturatedFormulaTwo (n k : ℕ) (hn : 1 ≤ n) :
    (saturatedCount 2 n k : ℚ) = saturatedFormulaTwo n k :=
  saturatedCount_eq_binomial hn

end WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted
