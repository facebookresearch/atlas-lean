/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
import Mathlib.Tactic.Ring

/-!
# Number of optimal 2-regular simple stacks on an even number of vertices

For every even natural number `n` with $n \ge 2$, the number of 2-regular simple stacks on $[n]$
with the largest number of arcs is $LO_0(n) = n(n+2)/8$.

Every stack with the largest number of arcs is saturated (adding any arc would exceed the
maximum), so $LO_0(n)$ is the number of optimal stacks. An optimal stack on $2m$ vertices has
$m - 1$ arcs; counting by the status of the first vertex gives the recurrence $f(m) = m + f(m-1)$
with $f(1) = 1$: the first vertex is free, or paired with a vertex that leaves an odd number
of vertices on both sides (0-based position `j` even, $2 \le j \le n - 2$), and each of these
$m$ cases forces a unique rest. Otherwise it is paired with the last vertex, which recurses
inside ($f(m-1)$ cases). Every other partner leaves an even side, which cannot hold enough
arcs. Hence $f(m) = m(m+1)/2 = n(n+2)/8$.

## Main results

* `kSaturatedCount_zero_of_even`: for every even `n` with $n \ge 2$,
  $LO_0(n) = n(n+2)/8$.

Source: P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol.
13(9) (2006), 1640–1657, Corollary 13, as stated in Guo, Jin, Sun and Weng, arXiv:2112.13087
(2021), equation (1.1).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

/-- **2-regular simple stacks as explicit predicates.** `IsStack n P` says that `P` is a set of
pairs $(i, j)$ with $i + 1 < j < n$ in which distinct pairs share no position and no two pairs
cross: by `isStack_iff_isStructure` this is `IsStructure` on `n` unit bases with every pair
allowed and minimum hairpin $2 - 1$. -/
private def IsStack (n : ℕ) (P : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ P, p.1 + 1 < p.2 ∧ p.2 < n) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
  ∀ p ∈ P, ∀ q ∈ P, ¬(p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- `IsStack` is `IsStructure` on `n` unit bases with every pair allowed and hairpin $2 - 1$. -/
private theorem isStack_iff_isStructure (n : ℕ) (P : Finset (ℕ × ℕ)) :
    IsStack n P ↔ IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate n ()) P :=
  Iff.symm (isStructure_unit_iff (2 - 1) n P)

/-- Shift pairs down by `c` (positions of an interval back to zero). -/
private def shiftDown (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 - c, p.2 - c)

/-- Shift pairs up by `c` (positions away from zero into an interval). -/
private def shiftUp (c : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + c, p.2 + c)

private theorem shiftDown_shiftUp (c : ℕ) (p : ℕ × ℕ) (h1 : c ≤ p.1) (h2 : c ≤ p.2) :
    shiftUp c (shiftDown c p) = p := by
  apply Prod.ext <;> dsimp [shiftUp, shiftDown] <;> omega

private theorem shiftUp_shiftDown (c : ℕ) (p : ℕ × ℕ) : shiftDown c (shiftUp c p) = p := by
  apply Prod.ext <;> dsimp [shiftUp, shiftDown] <;> omega

private theorem injOn_shiftDown (c : ℕ) (P : Finset (ℕ × ℕ))
    (h : ∀ p ∈ P, c ≤ p.1 ∧ c ≤ p.2) : Set.InjOn (shiftDown c) ↑P := by
  intro p hp q hq heq
  have hp' := h p hp
  have hq' := h q hq
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  dsimp [shiftDown] at e1 e2
  apply Prod.ext <;> omega

private theorem injective_shiftUp (c : ℕ) : Function.Injective (shiftUp c) := by
  intro a b heq
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  dsimp [shiftUp] at e1 e2
  apply Prod.ext <;> omega

private theorem card_image_shiftDown (c : ℕ) (P : Finset (ℕ × ℕ))
    (h : ∀ p ∈ P, c ≤ p.1 ∧ c ≤ p.2) : (P.image (shiftDown c)).card = P.card :=
  Finset.card_image_of_injOn (injOn_shiftDown c P h)

private theorem card_image_shiftUp (c : ℕ) (Q : Finset (ℕ × ℕ)) :
    (Q.image (shiftUp c)).card = Q.card :=
  Finset.card_image_of_injective _ (injective_shiftUp c)

/-- Shifting a stack on an interval down preserves the stack property. -/
private theorem isStack_image_shiftDown (c s : ℕ) (P : Finset (ℕ × ℕ))
    (hloop : ∀ p ∈ P, p.1 + 1 < p.2) (hb : ∀ p ∈ P, c ≤ p.1 ∧ p.2 < c + s)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hnc : ∀ p ∈ P, ∀ q ∈ P, ¬(p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)) :
    IsStack s (P.image (shiftDown c)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    have hl := hloop q hq
    have hbq := hb q hq
    dsimp [shiftDown]
    constructor <;> omega
  · intro r hr t ht hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have hd := hdisj q hq q' hq' (fun h => hne (by rw [h]))
    have bq := hb q hq
    have bq' := hb q' hq'
    have hl := hloop q hq
    have hl' := hloop q' hq'
    dsimp [shiftDown]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro r hr t ht hcross
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have bq := hb q hq
    have bq' := hb q' hq'
    have hl := hloop q hq
    have hl' := hloop q' hq'
    dsimp [shiftDown] at hcross
    obtain ⟨c1, c2, c3⟩ := hcross
    exact hnc q hq q' hq' ⟨by omega, by omega, by omega⟩

/-- Shifting a stack up preserves the stack property. -/
private theorem isStack_image_shiftUp (c s : ℕ) (Q : Finset (ℕ × ℕ)) (hQ : IsStack s Q) :
    IsStack (c + s) (Q.image (shiftUp c)) := by
  obtain ⟨hbQ, hdQ, hnQ⟩ := hQ
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    have hbq := hbQ q hq
    dsimp [shiftUp]
    constructor <;> omega
  · intro r hr t ht hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    have hd := hdQ q hq q' hq' (fun h => hne (by rw [h]))
    dsimp [shiftUp]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro r hr t ht hcross
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp ht
    dsimp [shiftUp] at hcross
    obtain ⟨c1, c2, c3⟩ := hcross
    exact hnQ q hq q' hq' ⟨by omega, by omega, by omega⟩

private theorem image_shiftUp_shiftDown (c : ℕ) (P : Finset (ℕ × ℕ))
    (h : ∀ p ∈ P, c ≤ p.1 ∧ c ≤ p.2) : (P.image (shiftDown c)).image (shiftUp c) = P := by
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨q, hq, rfl⟩, hpr⟩
    have hq' := h q hq
    rw [shiftDown_shiftUp c q hq'.1 hq'.2] at hpr
    subst hpr
    exact hq
  · intro hp
    exact ⟨shiftDown c p, ⟨p, hp, rfl⟩, shiftDown_shiftUp c p (h p hp).1 (h p hp).2⟩

private theorem image_shiftDown_shiftUp (c : ℕ) (Q : Finset (ℕ × ℕ)) :
    (Q.image (shiftUp c)).image (shiftDown c) = Q := by
  ext p
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨q, hq, rfl⟩, hpr⟩
    rw [shiftUp_shiftDown] at hpr
    subst hpr
    exact hq
  · intro hp
    exact ⟨shiftUp c p, ⟨p, hp, rfl⟩, shiftUp_shiftDown c p⟩

/-- Arcs strictly inside `(0, j)`: pairs ending before `j`. -/
private def inside (j : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := P.filter fun p => p.2 < j

/-- Arcs strictly outside `(0, j)`: pairs starting after `j`. -/
private def outside (j : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := P.filter fun p => j < p.1

/-- Position `0` is in at most one pair of a stack. -/
private theorem unique_zero_pair (n : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (j j' : ℕ) (hj : (0, j) ∈ P) (hj' : (0, j') ∈ P) : j = j' := by
  by_contra hne
  have hdiff : (0, j) ≠ (0, j') := fun h => hne (congrArg Prod.snd h)
  have hd := hP.2.1 (0, j) hj (0, j') hj' hdiff
  exact hd.1 rfl

/-- Every other pair of a stack containing `(0, j)` is strictly inside or outside it. -/
private theorem decomp_mem (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) (p : ℕ × ℕ) (hp : p ∈ P) (hne : p ≠ (0, j)) : p.2 < j ∨ j < p.1 := by
  obtain ⟨hb, hd, hn⟩ := hP
  have hbj := hb (0, j) hj
  have hd' := hd p hp (0, j) hj hne
  have hnc := hn (0, j) hj p hp
  omega

/-- A stack containing `(0, j)` is that pair plus its inside and outside arcs. -/
private theorem decomp_union (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) : P = insert (0, j) (inside j P ∪ outside j P) := by
  ext p
  simp only [Finset.mem_insert, Finset.mem_union, inside, outside, Finset.mem_filter]
  constructor
  · intro hp
    by_cases heq : p = (0, j)
    · exact Or.inl heq
    · rcases decomp_mem n j P hP hj p hp heq with h | h
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
  · rintro (rfl | ⟨hp, -⟩ | ⟨hp, -⟩)
    · exact hj
    · exact hp
    · exact hp

private theorem decomp_notMem (j : ℕ) (P : Finset (ℕ × ℕ)) :
    (0, j) ∉ inside j P ∪ outside j P := by
  simp [inside, outside]

private theorem decomp_disjoint (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P) :
    Disjoint (inside j P) (outside j P) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [inside, Finset.mem_filter] at hp1
  rw [outside, Finset.mem_filter] at hp2
  have hl := (hP.1 p hp1.1).1
  omega

/-- Cardinality of the inside/outside decomposition. -/
private theorem decomp_card (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) : P.card = 1 + (inside j P).card + (outside j P).card := by
  conv_lhs => rw [decomp_union n j P hP hj, Finset.card_insert_of_notMem (decomp_notMem j P),
    Finset.card_union_of_disjoint (decomp_disjoint n j P hP)]
  omega

/-- Bounds for pairs strictly inside `(0, j)`. -/
private theorem inside_mem_bounds (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) (p : ℕ × ℕ) (hp : p ∈ inside j P) : 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 < j := by
  rw [inside, Finset.mem_filter] at hp
  have hbj := (hP.1 (0, j) hj).1
  have hne : p ≠ (0, j) := by
    rintro rfl
    simp at hp
  have hd := hP.2.1 p hp.1 (0, j) hj hne
  have hl := (hP.1 p hp.1).1
  omega

/-- Bounds for pairs strictly outside `(0, j)`. -/
private theorem outside_mem_bounds (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (p : ℕ × ℕ) (hp : p ∈ outside j P) : j + 1 ≤ p.1 ∧ j + 1 ≤ p.2 ∧ p.2 < n := by
  rw [outside, Finset.mem_filter] at hp
  have hb := hP.1 p hp.1
  omega

/-- The inside arcs, shifted down, form a stack. -/
private theorem isStack_inside_shifted (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) : IsStack (j - 1) ((inside j P).image (shiftDown 1)) := by
  have hbj := (hP.1 (0, j) hj).1
  apply isStack_image_shiftDown 1 (j - 1)
  · intro p hp
    exact ((hP.1 p (Finset.filter_subset _ _ hp)).1)
  · intro p hp
    have hb := inside_mem_bounds n j P hP hj p hp
    omega
  · intro p hp q hq hne
    exact hP.2.1 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq) hne
  · intro p hp q hq
    exact hP.2.2 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq)

/-- The outside arcs, shifted down, form a stack. -/
private theorem isStack_outside_shifted (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) : IsStack (n - 1 - j) ((outside j P).image (shiftDown (j + 1))) := by
  have hbj := hP.1 (0, j) hj
  apply isStack_image_shiftDown (j + 1) (n - 1 - j)
  · intro p hp
    exact ((hP.1 p (Finset.filter_subset _ _ hp)).1)
  · intro p hp
    have hb := outside_mem_bounds n j P hP p hp
    omega
  · intro p hp q hq hne
    exact hP.2.1 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq) hne
  · intro p hp q hq
    exact hP.2.2 p (Finset.filter_subset _ _ hp) q (Finset.filter_subset _ _ hq)

private theorem card_inside_image (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hj : (0, j) ∈ P) : ((inside j P).image (shiftDown 1)).card = (inside j P).card := by
  apply card_image_shiftDown
  intro p hp
  have hb := inside_mem_bounds n j P hP hj p hp
  omega

private theorem card_outside_image (n j : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P) :
    ((outside j P).image (shiftDown (j + 1))).card = (outside j P).card := by
  apply card_image_shiftDown
  intro p hp
  have hb := outside_mem_bounds n j P hP p hp
  omega

/-- A stack with position `0` free, shifted down, is a stack on one fewer position. -/
private theorem isStack_free_shifted (n : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hn : 1 ≤ n) (hfree : ∀ p ∈ P, p.1 ≠ 0) : IsStack (n - 1) (P.image (shiftDown 1)) := by
  apply isStack_image_shiftDown 1 (n - 1)
  · intro p hp
    exact (hP.1 p hp).1
  · intro p hp
    have hb := hP.1 p hp
    have hf := hfree p hp
    omega
  · exact hP.2.1
  · exact hP.2.2

private theorem card_free_image (n : ℕ) (P : Finset (ℕ × ℕ)) (hP : IsStack n P)
    (hfree : ∀ p ∈ P, p.1 ≠ 0) : (P.image (shiftDown 1)).card = P.card := by
  apply card_image_shiftDown
  intro p hp
  have hb := (hP.1 p hp).1
  have hf := hfree p hp
  omega

/-- Gluing an outer pair with inside and outside stacks gives a stack. -/
private theorem isStack_glue (s1 s2 : ℕ) (hs1 : 1 ≤ s1) (Q1 Q2 : Finset (ℕ × ℕ))
    (h1 : IsStack s1 Q1) (h2 : IsStack s2 Q2) :
    IsStack (s1 + 2 + s2)
      (insert (0, s1 + 1) (Q1.image (shiftUp 1) ∪ Q2.image (shiftUp (s1 + 2)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · constructor <;> dsimp only <;> omega
    · have bq := h1.1 q hq
      dsimp [shiftUp]
      constructor <;> omega
    · have bq := h2.1 q hq
      dsimp [shiftUp]
      constructor <;> omega
  · intro r hr t ht hne
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hr ht
    rcases hr with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      rcases ht with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · exact absurd rfl hne
    · have bq' := h1.1 q' hq'
      dsimp [shiftUp]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have bq' := h2.1 q' hq'
      dsimp [shiftUp]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have bq := h1.1 q hq
      dsimp [shiftUp]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · by_cases heq : q = q'
      · subst heq
        exact absurd rfl hne
      · have hd := h1.2.1 q hq q' hq' heq
        dsimp [shiftUp]
        exact ⟨by omega, by omega, by omega, by omega⟩
    · have bq := h1.1 q hq
      have bq' := h2.1 q' hq'
      dsimp [shiftUp]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have bq := h2.1 q hq
      dsimp [shiftUp]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have bq := h2.1 q hq
      have bq' := h1.1 q' hq'
      dsimp [shiftUp]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · by_cases heq : q = q'
      · subst heq
        exact absurd rfl hne
      · have hd := h2.2.1 q hq q' hq' heq
        dsimp [shiftUp]
        exact ⟨by omega, by omega, by omega, by omega⟩
  · intro r hr t ht hcross
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hr ht
    rcases hr with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
      rcases ht with rfl | ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · dsimp only at hcross
      omega
    · have bq' := h1.1 q' hq'
      dsimp [shiftUp] at hcross
      omega
    · dsimp [shiftUp] at hcross
      omega
    · dsimp [shiftUp] at hcross
      omega
    · dsimp [shiftUp] at hcross
      obtain ⟨c1, c2, c3⟩ := hcross
      exact h1.2.2 q hq q' hq' ⟨by omega, by omega, by omega⟩
    · have bq := h1.1 q hq
      dsimp [shiftUp] at hcross
      omega
    · dsimp [shiftUp] at hcross
      omega
    · have bq' := h1.1 q' hq'
      dsimp [shiftUp] at hcross
      omega
    · dsimp [shiftUp] at hcross
      obtain ⟨c1, c2, c3⟩ := hcross
      exact h2.2.2 q hq q' hq' ⟨by omega, by omega, by omega⟩

/-- Cardinality of a glued stack. -/
private theorem card_glue (s1 : ℕ) (Q1 Q2 : Finset (ℕ × ℕ)) (h1 : IsStack s1 Q1) :
    (insert (0, s1 + 1) (Q1.image (shiftUp 1) ∪ Q2.image (shiftUp (s1 + 2)))).card =
    1 + Q1.card + Q2.card := by
  have hdisj : Disjoint (Q1.image (shiftUp 1)) (Q2.image (shiftUp (s1 + 2))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨q', hq', heq⟩ := Finset.mem_image.mp hp2
    have e1 := congrArg Prod.fst heq
    have bq := h1.1 q hq
    dsimp [shiftUp] at e1
    omega
  have hmem : (0, s1 + 1) ∉ Q1.image (shiftUp 1) ∪ Q2.image (shiftUp (s1 + 2)) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or]
    constructor
    · rintro ⟨q, -, heq⟩
      have e1 := congrArg Prod.fst heq
      dsimp [shiftUp] at e1
      omega
    · rintro ⟨q, -, heq⟩
      have e1 := congrArg Prod.fst heq
      dsimp [shiftUp] at e1
      omega
  rw [Finset.card_insert_of_notMem hmem, Finset.card_union_of_disjoint hdisj,
    card_image_shiftUp, card_image_shiftUp]
  omega

/-- The stacks on `n` positions with `c` pairs. -/
private noncomputable def optSet (n c : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (structures (fun _ _ : Unit => True) (2 - 1) (List.replicate n ())).filter fun P => P.card = c

private theorem mem_optSet (n c : ℕ) (P : Finset (ℕ × ℕ)) :
    P ∈ optSet n c ↔ IsStack n P ∧ P.card = c := by
  simp only [optSet, Finset.mem_filter, mem_structures, ← isStack_iff_isStructure]

/-- Every stack on `s` positions has at most `(s - 1) / 2` pairs. -/
private theorem card_le_of_isStack (s : ℕ) (Q : Finset (ℕ × ℕ)) (hQ : IsStack s Q) :
    Q.card ≤ (s - 1) / 2 := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h := card_le_of_isStructure ((isStack_iff_isStructure s Q).mp hQ) hne
    omega

private theorem isStack_zero_empty (P : Finset (ℕ × ℕ)) (hP : IsStack 0 P) : P = ∅ :=
  eq_empty_of_le (m := 2) (by omega) ((isStack_iff_isStructure 0 P).mp hP)

/-- The only stack with no pairs is the empty one. -/
private theorem optSet_zero_card (n : ℕ) : (optSet n 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext P
  simp only [Finset.mem_singleton]
  rw [mem_optSet]
  constructor
  · rintro ⟨-, hcard⟩
    exact Finset.card_eq_zero.mp hcard
  · rintro rfl
    exact ⟨⟨by simp, by simp, by simp⟩, Finset.card_empty⟩

/-- There is no stack with more than the maximum number of pairs. -/
private theorem optSet_empty_of_lt (s c : ℕ) (h : (s - 1) / 2 < c) : optSet s c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_optSet] at hP
  have hle := card_le_of_isStack s P hP.1
  omega

/-- Stacks on `n` positions with `c` pairs in which position `0` is free. -/
private noncomputable def freeSet (n c : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (optSet n c).filter fun P => ∀ p ∈ P, p.1 ≠ 0

/-- Stacks on `n` positions with `c` pairs that contain the pair `(0, j)`. -/
private noncomputable def pairSet (n c j : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (optSet n c).filter fun P => (0, j) ∈ P

/-- Stacks on `n` positions with `c` pairs in which position `0` is matched. -/
private noncomputable def matchedSet (n c : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (optSet n c).filter fun P => ¬∀ p ∈ P, p.1 ≠ 0

private theorem card_optSet_eq (n c : ℕ) :
    (optSet n c).card = (freeSet n c).card + (matchedSet n c).card := by
  have h := Finset.card_filter_add_card_filter_not (s := optSet n c)
    (fun P : Finset (ℕ × ℕ) => ∀ p ∈ P, p.1 ≠ 0)
  exact h.symm

/-- The matched stacks are the union over `j` of the stacks containing `(0, j)`. -/
private theorem matchedSet_eq_biUnion (n c : ℕ) :
    matchedSet n c = (Finset.Ico 2 n).biUnion fun j => pairSet n c j := by
  ext P
  simp only [matchedSet, pairSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico,
    mem_optSet]
  constructor
  · rintro ⟨⟨hP, hcard⟩, hne⟩
    have hex : ∃ p ∈ P, p.1 = 0 := by
      by_contra hcon
      exact hne (fun p hp hzero => hcon ⟨p, hp, hzero⟩)
    obtain ⟨p, hpP, hp0⟩ := hex
    have hpeq : p = (0, p.2) := Prod.ext hp0 rfl
    rw [hpeq] at hpP
    have hb := hP.1 (0, p.2) hpP
    dsimp only at hb
    exact ⟨p.2, ⟨by omega, by omega⟩, ⟨hP, hcard⟩, hpP⟩
  · rintro ⟨j, ⟨hj2, hjn⟩, ⟨hP, hcard⟩, hjP⟩
    refine ⟨⟨hP, hcard⟩, ?_⟩
    intro hall
    exact hall (0, j) hjP rfl

private theorem pairwiseDisjoint_pairSet (n c : ℕ) :
    ((Finset.Ico 2 n : Set ℕ).PairwiseDisjoint fun j => pairSet n c j) := by
  intro j _ j' _ hne
  change Disjoint (pairSet n c j) (pairSet n c j')
  rw [Finset.disjoint_left]
  intro P hP1 hP2
  simp only [pairSet, Finset.mem_filter, mem_optSet] at hP1 hP2
  exact hne (unique_zero_pair n P hP1.1.1 j j' hP1.2 hP2.2)

private theorem card_matchedSet_eq (n c : ℕ) :
    (matchedSet n c).card = ∑ j ∈ Finset.Ico 2 n, (pairSet n c j).card := by
  rw [matchedSet_eq_biUnion, Finset.card_biUnion (pairwiseDisjoint_pairSet n c)]

/-- A fiber is empty when the inside and outside maxima cannot reach the count. -/
private theorem pairSet_empty_of (n c j : ℕ)
    (h : 1 + ((j - 1) - 1) / 2 + ((n - 1 - j) - 1) / 2 < c) : pairSet n c j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [pairSet, Finset.mem_filter, mem_optSet] at hP
  obtain ⟨⟨hS, hcard⟩, hjP⟩ := hP
  have hin := card_le_of_isStack (j - 1) _ (isStack_inside_shifted n j P hS hjP)
  have hout := card_le_of_isStack (n - 1 - j) _ (isStack_outside_shifted n j P hS hjP)
  rw [card_inside_image n j P hS hjP] at hin
  rw [card_outside_image n j P hS] at hout
  have hdecomp := decomp_card n j P hS hjP
  omega

/-- Gluing with the outer pair written as `(0, j)`. -/
private theorem isStack_glue_j (j s2 : ℕ) (hj : 2 ≤ j) (Q1 Q2 : Finset (ℕ × ℕ))
    (h1 : IsStack (j - 1) Q1) (h2 : IsStack s2 Q2) :
    IsStack (j + 1 + s2) (insert (0, j) (Q1.image (shiftUp 1) ∪ Q2.image (shiftUp (j + 1)))) := by
  have e1 : j - 1 + 1 = j := by omega
  have e2 : j - 1 + 2 = j + 1 := by omega
  have h := isStack_glue (j - 1) s2 (by omega) Q1 Q2 h1 h2
  rwa [e1, e2] at h

private theorem card_glue_j (j : ℕ) (hj : 2 ≤ j) (Q1 Q2 : Finset (ℕ × ℕ))
    (h1 : IsStack (j - 1) Q1) :
    (insert (0, j) (Q1.image (shiftUp 1) ∪ Q2.image (shiftUp (j + 1)))).card =
    1 + Q1.card + Q2.card := by
  have e1 : j - 1 + 1 = j := by omega
  have e2 : j - 1 + 2 = j + 1 := by omega
  have h := card_glue (j - 1) Q1 Q2 h1
  rwa [e1, e2] at h

/-- One-sided gluing: an outer pair with only inside arcs. -/
private theorem isStack_glue_j_one (j : ℕ) (hj : 2 ≤ j) (Q : Finset (ℕ × ℕ))
    (hQ : IsStack (j - 1) Q) : IsStack (j + 1) (insert (0, j) (Q.image (shiftUp 1))) := by
  have hEmpty : IsStack 0 (∅ : Finset (ℕ × ℕ)) := ⟨by simp, by simp, by simp⟩
  have h := isStack_glue_j j 0 hj Q ∅ hQ hEmpty
  simpa [Finset.image_empty, Finset.union_empty, add_zero] using h

private theorem card_glue_j_one (j : ℕ) (Q : Finset (ℕ × ℕ)) :
    (insert (0, j) (Q.image (shiftUp 1))).card = 1 + Q.card := by
  have hmem : (0, j) ∉ Q.image (shiftUp 1) := by
    intro hmem'
    obtain ⟨q, -, heq⟩ := Finset.mem_image.mp hmem'
    have e1 := congrArg Prod.fst heq
    dsimp [shiftUp] at e1
    omega
  rw [Finset.card_insert_of_notMem hmem, card_image_shiftUp]
  omega

/-- Stacks with `0` free biject with stacks on one fewer position. -/
private theorem card_freeSet_eq (n c : ℕ) (hn : 1 ≤ n) :
    (freeSet n c).card = (optSet (n - 1) c).card := by
  refine Finset.card_nbij (fun P => P.image (shiftDown 1)) ?_ ?_ ?_
  · intro P hP
    simp only [freeSet, Finset.mem_coe, Finset.mem_filter, mem_optSet] at hP
    obtain ⟨⟨hS, hcard⟩, hfree⟩ := hP
    simp only [Finset.mem_coe, mem_optSet]
    refine ⟨isStack_free_shifted n P hS hn hfree, ?_⟩
    rw [card_free_image n P hS hfree]
    exact hcard
  · intro P1 h1 P2 h2 heq
    dsimp only at heq
    simp only [freeSet, Finset.mem_coe, Finset.mem_filter, mem_optSet] at h1 h2
    obtain ⟨⟨hS1, -⟩, hfree1⟩ := h1
    obtain ⟨⟨hS2, -⟩, hfree2⟩ := h2
    have b1 : ∀ p ∈ P1, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro p hp
      have hb := (hS1.1 p hp).1
      have hf := hfree1 p hp
      omega
    have b2 : ∀ p ∈ P2, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro p hp
      have hb := (hS2.1 p hp).1
      have hf := hfree2 p hp
      omega
    have e1 := image_shiftUp_shiftDown 1 P1 b1
    have e2 := image_shiftUp_shiftDown 1 P2 b2
    have heq2 := congrArg (Finset.image (shiftUp 1)) heq
    rwa [e1, e2] at heq2
  · intro Q hQ
    simp only [Finset.mem_coe, mem_optSet] at hQ
    obtain ⟨hS, hcard⟩ := hQ
    refine ⟨Q.image (shiftUp 1), ?_, image_shiftDown_shiftUp 1 Q⟩
    simp only [freeSet, Finset.mem_coe, Finset.mem_filter, mem_optSet]
    have hn1 : 1 + (n - 1) = n := by omega
    have hS' := isStack_image_shiftUp 1 (n - 1) Q hS
    rw [hn1] at hS'
    refine ⟨⟨hS', ?_⟩, ?_⟩
    · rw [card_image_shiftUp]
      exact hcard
    · intro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      dsimp [shiftUp]
      omega

/-- Stacks with `(0, n - 1)` biject with stacks on the inside positions. -/
private theorem card_pairSet_last (n c : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c) :
    (pairSet n c (n - 1)).card = (optSet (n - 2) (c - 1)).card := by
  refine Finset.card_nbij (fun P => (inside (n - 1) P).image (shiftDown 1)) ?_ ?_ ?_
  · intro P hP
    simp only [pairSet, Finset.mem_coe, Finset.mem_filter, mem_optSet] at hP
    obtain ⟨⟨hS, hcard⟩, hjP⟩ := hP
    simp only [Finset.mem_coe, mem_optSet]
    have e1 : n - 1 - 1 = n - 2 := by omega
    have e2 : n - 1 - (n - 1) = 0 := by omega
    have hstack := isStack_inside_shifted n (n - 1) P hS hjP
    rw [e1] at hstack
    have hout := isStack_outside_shifted n (n - 1) P hS hjP
    rw [e2] at hout
    have hout0 : outside (n - 1) P = ∅ := by
      have hempty := isStack_zero_empty _ hout
      rwa [Finset.image_eq_empty] at hempty
    have hdecomp := decomp_card n (n - 1) P hS hjP
    have hcin := card_inside_image n (n - 1) P hS hjP
    rw [hout0, Finset.card_empty] at hdecomp
    refine ⟨hstack, ?_⟩
    omega
  · intro P1 h1 P2 h2 heq
    dsimp only at heq
    simp only [pairSet, Finset.mem_coe, Finset.mem_filter, mem_optSet] at h1 h2
    obtain ⟨⟨hS1, -⟩, hjP1⟩ := h1
    obtain ⟨⟨hS2, -⟩, hjP2⟩ := h2
    have e2 : n - 1 - (n - 1) = 0 := by omega
    have hout1 := isStack_outside_shifted n (n - 1) P1 hS1 hjP1
    have hout2 := isStack_outside_shifted n (n - 1) P2 hS2 hjP2
    rw [e2] at hout1 hout2
    have ho1 : outside (n - 1) P1 = ∅ := by
      have hempty := isStack_zero_empty _ hout1
      rwa [Finset.image_eq_empty] at hempty
    have ho2 : outside (n - 1) P2 = ∅ := by
      have hempty := isStack_zero_empty _ hout2
      rwa [Finset.image_eq_empty] at hempty
    have b1 : ∀ p ∈ inside (n - 1) P1, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro p hp
      have hb := inside_mem_bounds n (n - 1) P1 hS1 hjP1 p hp
      omega
    have b2 : ∀ p ∈ inside (n - 1) P2, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro p hp
      have hb := inside_mem_bounds n (n - 1) P2 hS2 hjP2 p hp
      omega
    have hr1 := image_shiftUp_shiftDown 1 (inside (n - 1) P1) b1
    have hr2 := image_shiftUp_shiftDown 1 (inside (n - 1) P2) b2
    have hin12 : inside (n - 1) P1 = inside (n - 1) P2 := by
      rw [← hr1, ← hr2, heq]
    have hu1 := decomp_union n (n - 1) P1 hS1 hjP1
    have hu2 := decomp_union n (n - 1) P2 hS2 hjP2
    rw [ho1, hin12] at hu1
    rw [ho2] at hu2
    exact hu1.trans hu2.symm
  · intro Q hQ
    simp only [Finset.mem_coe, mem_optSet] at hQ
    obtain ⟨hS, hcard⟩ := hQ
    refine ⟨insert (0, n - 1) (Q.image (shiftUp 1)), ?_, ?_⟩
    · simp only [pairSet, Finset.mem_coe, Finset.mem_filter, mem_optSet, Finset.mem_insert]
      have e1 : n - 1 - 1 = n - 2 := by omega
      have e3 : n - 1 + 1 = n := by omega
      have hQ' : IsStack (n - 1 - 1) Q := by
        rw [e1]
        exact hS
      have hglue := isStack_glue_j_one (n - 1) (by omega) Q hQ'
      rw [e3] at hglue
      refine ⟨⟨hglue, ?_⟩, ?_⟩
      · rw [card_glue_j_one]
        omega
      · exact Or.inl trivial
    · dsimp only
      have hfil : inside (n - 1) (insert (0, n - 1) (Q.image (shiftUp 1))) =
          Q.image (shiftUp 1) := by
        simp only [inside, Finset.filter_insert]
        have hfalse : ¬ (0, n - 1).2 < n - 1 := by
          dsimp only
          omega
        rw [ite_eq_right hfalse]
        apply Finset.filter_true_of_mem
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have bq := (hS.1 q hq).2
        dsimp [shiftUp]
        omega
      rw [hfil, image_shiftDown_shiftUp]

/-- On an odd number of positions there is exactly one optimal stack. -/
private theorem odd_optSet_card (t : ℕ) : (optSet (2 * t + 1) t).card = 1 := by
  induction t with
  | zero => exact optSet_zero_card 1
  | succ t ih =>
    have hfree : freeSet (2 * (t + 1) + 1) (t + 1) = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [card_freeSet_eq _ _ (by omega)]
      have e : 2 * (t + 1) + 1 - 1 = 2 * (t + 1) := by omega
      rw [e, optSet_empty_of_lt _ _ (by omega), Finset.card_empty]
    have hsmall : ∀ j ∈ Finset.Ico 2 (2 * (t + 1)),
        pairSet (2 * (t + 1) + 1) (t + 1) j = ∅ := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      apply pairSet_empty_of
      omega
    have hlast : (pairSet (2 * (t + 1) + 1) (t + 1) (2 * (t + 1))).card = 1 := by
      have h := card_pairSet_last (2 * (t + 1) + 1) (t + 1) (by omega) (by omega)
      have e1 : 2 * (t + 1) + 1 - 1 = 2 * (t + 1) := by omega
      have e2 : 2 * (t + 1) + 1 - 2 = 2 * t + 1 := by omega
      have e3 : t + 1 - 1 = t := by omega
      rw [e1, e2, e3] at h
      rw [h]
      exact ih
    have hcard := card_optSet_eq (2 * (t + 1) + 1) (t + 1)
    rw [hfree, Finset.card_empty, card_matchedSet_eq] at hcard
    have hzero : ∑ j ∈ Finset.Ico 2 (2 * (t + 1)),
        (pairSet (2 * (t + 1) + 1) (t + 1) j).card = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hsmall j hj, Finset.card_empty]
    have hsum : ∑ j ∈ Finset.Ico 2 (2 * (t + 1) + 1),
        (pairSet (2 * (t + 1) + 1) (t + 1) j).card = 1 := by
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ 2 * (t + 1)), hzero, hlast, zero_add]
    rw [hsum] at hcard
    omega

/-- Optimal stacks on an odd number of positions are unique. -/
private theorem odd_optSet_unique (t : ℕ) (Q Q' : Finset (ℕ × ℕ))
    (hQ : Q ∈ optSet (2 * t + 1) t) (hQ' : Q' ∈ optSet (2 * t + 1) t) : Q = Q' := by
  have h := odd_optSet_card t
  rw [Finset.card_eq_one] at h
  obtain ⟨Q0, hQ0⟩ := h
  rw [hQ0] at hQ hQ'
  rw [Finset.mem_singleton] at hQ hQ'
  rw [hQ, hQ']

/-- Optimal stacks on an odd number of positions exist. -/
private theorem odd_optSet_nonempty (t : ℕ) : (optSet (2 * t + 1) t).Nonempty := by
  have h := odd_optSet_card t
  rw [Finset.card_eq_one] at h
  obtain ⟨Q0, hQ0⟩ := h
  refine ⟨Q0, ?_⟩
  rw [hQ0]
  exact Finset.mem_singleton_self Q0

/-- For even `n` and even `j` with `2 ≤ j ≤ n - 2`, the stacks on `n` positions with the
largest number `n / 2 - 1` of pairs that contain `(0, j)` form a singleton: both sides have
an odd number of positions and carry their maximum number of pairs, so each side is the
unique optimal stack. -/
private theorem even_pairSet_card_one (n c j : ℕ) (hn : Even n) (hjev : Even j)
    (hj2 : 2 ≤ j) (hjn : j + 2 ≤ n) (hc : n / 2 = c + 1) :
    (pairSet n c j).card = 1 := by
  obtain ⟨rn, hrn⟩ := hn
  obtain ⟨rj, hrj⟩ := hjev
  obtain ⟨Q1, hQ1mem⟩ := odd_optSet_nonempty ((j - 2) / 2)
  obtain ⟨Q2, hQ2mem⟩ := odd_optSet_nonempty ((n - 2 - j) / 2)
  have ho1 : j - 1 = 2 * ((j - 2) / 2) + 1 := by omega
  have ho2 : n - 1 - j = 2 * ((n - 2 - j) / 2) + 1 := by omega
  have hmax : (j - 2) / 2 + (n - 2 - j) / 2 = c - 1 := by omega
  rw [mem_optSet] at hQ1mem hQ2mem
  obtain ⟨hQ1S, hQ1c⟩ := hQ1mem
  obtain ⟨hQ2S, hQ2c⟩ := hQ2mem
  have hQ1S' : IsStack (j - 1) Q1 := by
    have h := hQ1S
    rwa [← ho1] at h
  have hQ2S' : IsStack (n - 1 - j) Q2 := by
    have h := hQ2S
    rwa [← ho2] at h
  rw [Finset.card_eq_one]
  refine ⟨insert (0, j) (Q1.image (shiftUp 1) ∪ Q2.image (shiftUp (j + 1))), ?_⟩
  ext P
  simp only [pairSet, Finset.mem_filter, mem_optSet, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hS, hcard⟩, hjP⟩
    have hin := card_le_of_isStack (j - 1) _ (isStack_inside_shifted n j P hS hjP)
    have houtS := isStack_outside_shifted n j P hS hjP
    have hout := card_le_of_isStack (n - 1 - j) _ houtS
    have hcin := card_inside_image n j P hS hjP
    have hcout := card_outside_image n j P hS
    have hdecomp := decomp_card n j P hS hjP
    have hin_eq : (inside j P).card = (j - 2) / 2 := by omega
    have hout_eq : (outside j P).card = (n - 2 - j) / 2 := by omega
    have h1mem : ((inside j P).image (shiftDown 1)) ∈
        optSet (2 * ((j - 2) / 2) + 1) ((j - 2) / 2) := by
      rw [mem_optSet, ← ho1]
      refine ⟨isStack_inside_shifted n j P hS hjP, ?_⟩
      rw [hcin]
      exact hin_eq
    have hQ1eq : ((inside j P).image (shiftDown 1)) = Q1 :=
      odd_optSet_unique ((j - 2) / 2) _ _ h1mem
        (by rw [mem_optSet]; exact ⟨hQ1S, hQ1c⟩)
    have h2mem : ((outside j P).image (shiftDown (j + 1))) ∈
        optSet (2 * ((n - 2 - j) / 2) + 1) ((n - 2 - j) / 2) := by
      rw [mem_optSet, ← ho2]
      refine ⟨houtS, ?_⟩
      rw [hcout]
      exact hout_eq
    have hQ2eq : ((outside j P).image (shiftDown (j + 1))) = Q2 :=
      odd_optSet_unique ((n - 2 - j) / 2) _ _ h2mem
        (by rw [mem_optSet]; exact ⟨hQ2S, hQ2c⟩)
    have b1 : ∀ p ∈ inside j P, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
      intro p hp
      have hb := inside_mem_bounds n j P hS hjP p hp
      omega
    have b2 : ∀ p ∈ outside j P, j + 1 ≤ p.1 ∧ j + 1 ≤ p.2 := by
      intro p hp
      have hb := outside_mem_bounds n j P hS p hp
      omega
    have hr1 := image_shiftUp_shiftDown 1 (inside j P) b1
    have hr2 := image_shiftUp_shiftDown (j + 1) (outside j P) b2
    have hu := decomp_union n j P hS hjP
    rw [hu, ← hr1, ← hr2, hQ1eq, hQ2eq]
  · intro hPeq
    rw [hPeq]
    have hglue := isStack_glue_j j (n - 1 - j) hj2 Q1 Q2 hQ1S' hQ2S'
    have en : j + 1 + (n - 1 - j) = n := by omega
    rw [en] at hglue
    have hcardG := card_glue_j j hj2 Q1 Q2 hQ1S'
    refine ⟨⟨hglue, ?_⟩, ?_⟩
    · rw [hcardG, hQ1c, hQ2c]
      omega
    · exact Finset.mem_insert_self _ _

/-- The even positions in an interval are twice the positions below. -/
private theorem filter_even_Ico_eq (m : ℕ) :
    (Finset.Ico 2 (2 * (m + 1 + 1) - 1)).filter Even =
    (Finset.Ico 1 (m + 2)).image (fun t => 2 * t) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨hj2, hjn⟩, hjev⟩
    obtain ⟨r, hr⟩ := hjev
    exact ⟨r, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨t, ⟨ht1, htm⟩, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact ⟨t, by omega⟩

/-- Optimal stacks on an even number of positions are triangular numbers. -/
private theorem even_optSet_card (m : ℕ) :
    (optSet (2 * (m + 1)) m).card = (m + 1) * (m + 2) / 2 := by
  induction m with
  | zero =>
    have h := optSet_zero_card 2
    simpa using h
  | succ m ih =>
    have hfree : (freeSet (2 * (m + 1 + 1)) (m + 1)).card = 1 := by
      rw [card_freeSet_eq _ _ (by omega)]
      have e : 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 := by omega
      rw [e]
      exact odd_optSet_card (m + 1)
    have hlast : (pairSet (2 * (m + 1 + 1)) (m + 1) (2 * (m + 1 + 1) - 1)).card =
        (m + 1) * (m + 2) / 2 := by
      have h := card_pairSet_last (2 * (m + 1 + 1)) (m + 1) (by omega) (by omega)
      have e1 : 2 * (m + 1 + 1) - 2 = 2 * (m + 1) := by omega
      have e2 : m + 1 - 1 = m := by omega
      rw [e1, e2] at h
      rw [h]
      exact ih
    have h1 : ∀ j ∈ Finset.Ico 2 (2 * (m + 1 + 1) - 1),
        (pairSet (2 * (m + 1 + 1)) (m + 1) j).card = (if Even j then 1 else 0) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      split_ifs with hev
      · exact even_pairSet_card_one (2 * (m + 1 + 1)) (m + 1) j (even_two_mul _) hev
          (by omega) (by omega) (by omega)
      · have hempty : pairSet (2 * (m + 1 + 1)) (m + 1) j = ∅ := by
          apply pairSet_empty_of
          have hodd : Odd j := Nat.not_even_iff_odd.mp hev
          obtain ⟨k, hk⟩ := hodd
          omega
        rw [hempty, Finset.card_empty]
    have hsum : ∑ j ∈ Finset.Ico 2 (2 * (m + 1 + 1) - 1),
        (pairSet (2 * (m + 1 + 1)) (m + 1) j).card = m + 1 := by
      have hinj : Function.Injective (fun t : ℕ => 2 * t) := by
        intro a b hab
        dsimp only at hab
        omega
      calc ∑ j ∈ Finset.Ico 2 (2 * (m + 1 + 1) - 1), (pairSet (2 * (m + 1 + 1)) (m + 1) j).card
          = ∑ j ∈ Finset.Ico 2 (2 * (m + 1 + 1) - 1), (if Even j then 1 else 0) :=
            Finset.sum_congr rfl h1
        _ = ((Finset.Ico 2 (2 * (m + 1 + 1) - 1)).filter Even).card :=
            Finset.sum_boole _ _
        _ = m + 1 := by
            rw [filter_even_Ico_eq, Finset.card_image_of_injective _ hinj, Nat.card_Ico]
            omega
    have hcard := card_optSet_eq (2 * (m + 1 + 1)) (m + 1)
    rw [hfree, card_matchedSet_eq] at hcard
    have hsplit := Finset.sum_Ico_succ_top (a := 2) (b := 2 * (m + 1 + 1) - 1) (by omega)
      (fun j => (pairSet (2 * (m + 1 + 1)) (m + 1) j).card)
    have eU : 2 * (m + 1 + 1) - 1 + 1 = 2 * (m + 1 + 1) := by omega
    rw [eU] at hsplit
    rw [hsplit, hsum, hlast] at hcard
    have hXY : (m + 1 + 1) * (m + 1 + 2) = (m + 1) * (m + 2) + 2 * (m + 2) := by ring
    omega

/-- A stack with the largest number of pairs is saturated: adding any pair would exceed
the maximum. -/
private theorem saturated_of_maxCard (n : ℕ) (P : Finset (ℕ × ℕ))
    (hmax : P.card = maxArcs 2 n) :
    ∀ a ∈ Finset.range n ×ˢ Finset.range n, a ∉ P →
      ¬ IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate n ()) (insert a P) := by
  intro a _ haP hins
  have hle := card_le_nussinov (fun _ _ : Unit => True) (2 - 1) (List.replicate n ()) _ hins
  rw [Finset.card_insert_of_notMem haP] at hle
  have hle' : P.card + 1 ≤ maxArcs 2 n := hle
  omega

private theorem maxArcs_two (n : ℕ) : maxArcs 2 n = (n - 1) / 2 := by
  have h : maxArcs 2 n = (n + 1 - 2) / 2 := maxArcs_eq (by omega) n
  omega

/-- `LO_0` counts the optimal stacks: saturation is automatic at the maximum. -/
private theorem kSaturatedCount_zero_eq (n : ℕ) :
    kSaturatedCount 0 n = (optSet n ((n - 1) / 2)).card := by
  unfold kSaturatedCount optSet
  rw [maxArcs_two]
  congr 1
  apply Finset.filter_congr
  intro P hP
  rw [mem_structures] at hP
  constructor
  · rintro ⟨-, hcard⟩
    omega
  · intro hcard
    have hmax : P.card = maxArcs 2 n := by
      rw [maxArcs_two]
      exact hcard
    exact ⟨saturated_of_maxCard n P hmax, by omega⟩

/-- **Number of optimal 2-regular simple stacks on an even number of vertices.** For every even
natural number `n` with $n \ge 2$, the number of 2-regular simple stacks on $[n]$ with the largest
number of arcs is $LO_0(n) = n(n+2)/8$.

Source: P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol.
13(9) (2006), 1640–1657, Corollary 13, as stated in Guo, Jin, Sun and Weng, arXiv:2112.13087
(2021), equation (1.1). -/
public theorem kSaturatedCount_zero_of_even (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    (kSaturatedCount 0 n : ℚ) = n * (n + 2) / 8 := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
  rw [kSaturatedCount_zero_eq]
  have eC : ((m' + 1) + (m' + 1) - 1) / 2 = m' := by omega
  have eN : (m' + 1) + (m' + 1) = 2 * (m' + 1) := by ring
  rw [eC, eN, even_optSet_card]
  have heven : Even ((m' + 1) * (m' + 2)) := Nat.even_mul_succ_self (m' + 1)
  obtain ⟨t, ht⟩ := heven
  have hdiv : (m' + 1) * (m' + 2) / 2 = t := by omega
  rw [hdiv]
  have htc : (m' + 1) * (m' + 2) = 2 * t := by omega
  have hcast : ((m' : ℚ) + 1) * ((m' : ℚ) + 2) = 2 * (t : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) htc
    push_cast at h
    exact h
  have htsplit : (t : ℚ) = ((m' : ℚ) + 1) * ((m' : ℚ) + 2) / 2 := by
    rw [hcast]
    ring
  rw [htsplit]
  push_cast
  ring

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfEven
