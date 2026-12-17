/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ForestPruning
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Pruning order of saturated RNA secondary structures

An RNA secondary structure of length `n` with minimum hairpin size `1` (every base pair skips
at least one position, i.e. no arc joins adjacent positions) is represented in dot-bracket form
as a `Diagram`, read from left to right: `point t` is an unpaired position followed by `t`, and
`arc a b` encloses `a` in a base pair and is followed by `b`. The syntax enforces disjoint
endpoints and noncrossing arcs.

`Diagram.toBasePairs` identifies valid diagrams of length `n` bijectively with the native
secondary structures `Cslib.Bioinformatics.RNA.PartitionFunction.structures (fun _ _ => True) 1
(List.replicate n ())`. A valid diagram is *saturated* when no noncrossing arc between
nonadjacent unpaired positions can be added (`Diagram.saturated_iff`). Erasing unpaired
positions produces an ordered forest (`BinaryTree Unit`) whose parallel chain-pruning order
(`BinaryTree.pruningOrder`) is Waterman's order.

This module proves termination bounds, the correspondence with `PartitionFunction.structures`,
positivity of the finite sample space `family n`, and the finite tail-sum identity
`meanOrder_eq_sum_tails` for the expected order under the uniform distribution.

## References

- [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and Saturated
  RNA Secondary Structures*][clote2009saturated]
- [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
  (§§1–3)][jin2012expected]
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRNAPruning

open Cslib.Bioinformatics.RNA.Nussinov (IsStructure)
open Cslib.Bioinformatics.RNA.PartitionFunction (structures mem_structures)

/-- A dot-bracket diagram of a noncrossing partial matching before enforcing the minimum
hairpin condition: an empty diagram, an unpaired position followed by a tail diagram, or a
paired arc enclosing an interior diagram and followed by a tail diagram.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
inductive Diagram where
  | nil
  | point (tail : Diagram)
  | arc (inside tail : Diagram)
  deriving DecidableEq

namespace Diagram

/-- The total number of positions of a dot-bracket diagram, counting $1$ for each unpaired
position and $2$ for the endpoints of each arc plus the lengths of its interior and suffix.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def length : Diagram → ℕ
  | .nil => 0
  | .point t => t.length + 1
  | .arc a b => a.length + b.length + 2

/-- The list of zero-based indices of unpaired positions in a dot-bracket diagram that are not
enclosed by any arc.

Source: derived here. -/
def exposed : Diagram → List ℕ
  | .nil => []
  | .point t => 0 :: t.exposed.map (· + 1)
  | .arc a b => b.exposed.map (· + (a.length + 2))

/-- Boolean test for a saturated RNA secondary structure: every arc encloses a nonempty
subdiagram, and no two nonadjacent exposed unpaired positions exist at any nesting level.

Source: [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and
Saturated RNA Secondary Structures*][clote2009saturated]. -/
def saturated : Diagram → Bool
  | .nil => true
  | .point t => t.saturated && t.exposed.all (· == 0)
  | .arc a b => a != .nil && a.saturated && b.saturated

/-- Concatenation (juxtaposition at the top nesting level) of two dot-bracket diagrams.

Source: derived here. -/
def append : Diagram → Diagram → Diagram
  | .nil, b => b
  | .point t, b => .point (t.append b)
  | .arc a t, b => .arc a (t.append b)

/-- Validity of a dot-bracket diagram as an RNA secondary structure with minimum hairpin size
$1$: every arc encloses a nonempty interior diagram.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def Valid : Diagram → Prop
  | .nil => True
  | .point t => t.Valid
  | .arc a b => a ≠ .nil ∧ a.Valid ∧ b.Valid

/-- Relation $d \to e$ asserting that the dot-bracket diagram $e$ is obtained from $d$ by
joining two nonadjacent unpaired positions with a single noncrossing arc (replacing
$\cdot u \cdot v$ with $(u)v$ for nonempty $u$ at some nesting level).

Source: [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and
Saturated RNA Secondary Structures*][clote2009saturated]. -/
inductive AddsArc : Diagram → Diagram → Prop where
  | enclose (a b : Diagram) (ha : a ≠ .nil) : AddsArc (.point (a.append (.point b))) (.arc a b)
  | afterPoint {b b' : Diagram} (h : AddsArc b b') : AddsArc (.point b) (.point b')
  | inside {a a' : Diagram} (b : Diagram) (h : AddsArc a a') : AddsArc (.arc a b) (.arc a' b)
  | afterArc (a : Diagram) {b b' : Diagram} (h : AddsArc b b') : AddsArc (.arc a b) (.arc a b')

private theorem length_mem_exposed (a b : Diagram) : a.length ∈ (a.append (.point b)).exposed := by
  induction a with
  | nil => simp [length, append, exposed]
  | point t ht => simp [length, append, exposed, ht]
  | arc a t _ ht =>
    simp only [length, append, exposed, List.mem_map]
    exact ⟨_, ht, by omega⟩

private theorem split_exposed (d : Diagram) {i : ℕ} (h : i ∈ d.exposed) :
    ∃ a b : Diagram, d = a.append (.point b) ∧ i = a.length := by
  induction d generalizing i with
  | nil => simp [exposed] at h
  | point t ht =>
    simp only [exposed, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨j, hj, rfl⟩
    · exact ⟨.nil, t, rfl, rfl⟩
    · obtain ⟨a, b, rfl, rfl⟩ := ht hj
      exact ⟨.point a, b, rfl, rfl⟩
  | arc c t _ ht =>
    simp only [exposed, List.mem_map] at h
    obtain ⟨j, hj, rfl⟩ := h
    obtain ⟨a, b, rfl, rfl⟩ := ht hj
    exact ⟨.arc c a, b, rfl, by simp only [length]; omega⟩

/-- For every dot-bracket diagram $d$, the Boolean saturation test returns true if and only if
$d$ is a valid RNA secondary structure (every arc encloses at least one position) to which no
noncrossing arc joining nonadjacent unpaired positions can be added. -/
theorem saturated_iff (d : Diagram) : d.saturated = true ↔ d.Valid ∧ ¬ ∃ e, d.AddsArc e := by
  induction d with
  | nil =>
    simp only [saturated, Valid, true_and, true_iff]
    rintro ⟨_, h⟩; cases h
  | point t ht =>
    simp only [saturated, Bool.and_eq_true, ht, List.all_eq_true, beq_iff_eq, Valid]
    constructor
    · rintro ⟨⟨hv, hm⟩, hx⟩
      refine ⟨hv, ?_⟩
      rintro ⟨_, h⟩
      cases h with
      | enclose a b ha =>
        have hz := hx a.length (length_mem_exposed a b)
        cases a <;> simp_all [length]
      | afterPoint h => exact hm ⟨_, h⟩
    · rintro ⟨hv, hm⟩
      refine ⟨⟨hv, ?_⟩, ?_⟩
      · rintro ⟨_, h⟩; exact hm ⟨_, AddsArc.afterPoint h⟩
      · intro i hi
        obtain ⟨a, b, rfl, rfl⟩ := split_exposed t hi
        by_contra hn
        exact hm ⟨_, AddsArc.enclose a b (by rintro rfl; exact hn rfl)⟩
  | arc a b ha hb =>
    simp only [saturated, Bool.and_eq_true, bne_iff_ne, ha, hb, Valid]
    constructor
    · rintro ⟨⟨hn, hav, ham⟩, hbv, hbm⟩
      refine ⟨⟨hn, hav, hbv⟩, ?_⟩
      rintro ⟨_, h⟩
      cases h with
      | inside _ h => exact ham ⟨_, h⟩
      | afterArc _ h => exact hbm ⟨_, h⟩
    · rintro ⟨⟨hn, hav, hbv⟩, hm⟩
      exact ⟨⟨hn, hav, fun ⟨_, h⟩ => hm ⟨_, AddsArc.inside b h⟩⟩, hbv,
        fun ⟨_, h⟩ => hm ⟨_, AddsArc.afterArc a h⟩⟩

/-- Erase all unpaired positions from a dot-bracket diagram while preserving the nesting and
left-to-right order of arcs as an unlabelled binary tree (in left-child right-sibling encoding
of the corresponding ordered forest).

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def erase : Diagram → BinaryTree Unit
  | .nil => .nil
  | .point t => t.erase
  | .arc a b => .node () a.erase b.erase

/-- For every dot-bracket diagram $d$, the number of arcs (internal nodes after erasing
unpaired positions) is at most the length of $d$. -/
theorem numNodes_erase_le_length (d : Diagram) : d.erase.numNodes ≤ d.length := by
  induction d with
  | nil => rfl
  | point t ht => simp only [erase, length]; omega
  | arc a b ha hb => simp only [erase, BinaryTree.numNodes, length]; omega

/-- The finite set of zero-based base pairs $(i, j)$ (shifted by an initial position offset)
encoded by a dot-bracket diagram.

Source: derived here. -/
def toBasePairs (offset : ℕ) : Diagram → Finset (ℕ × ℕ)
  | .nil => ∅
  | .point t => t.toBasePairs (offset + 1)
  | .arc a b =>
      insert (offset, offset + a.length + 1)
        (a.toBasePairs (offset + 1) ∪ b.toBasePairs (offset + a.length + 2))

private theorem mem_toBasePairs_bounds (d : Diagram) (off : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ d.toBasePairs off) : off ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < off + d.length := by
  induction d generalizing off with
  | nil => simp [toBasePairs] at hp
  | point t ht =>
    have h := ht (off + 1) hp
    simp only [length]
    omega
  | arc a b ha hb =>
    simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hp
    simp only [length]
    rcases hp with rfl | hp | hp
    · omega
    · have h := ha (off + 1) hp
      omega
    · have h := hb (off + a.length + 2) hp
      omega

private theorem toBasePairs_isStructure_shift (d : Diagram) (off n : ℕ)
    (hv : d.Valid) (hlen : off + d.length ≤ n) :
    IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) (d.toBasePairs off) := by
  induction d generalizing off with
  | nil =>
    exact ⟨by simp [toBasePairs], by simp [toBasePairs],
      by simp [toBasePairs], by simp [toBasePairs]⟩
  | point t ht =>
    simp only [length] at hlen
    exact ht (off + 1) hv (by omega)
  | arc a b ha hb =>
    rcases hv with ⟨hne, hav, hbv⟩
    have ha_pos : 1 ≤ a.length := by
      cases a with
      | nil => exact absurd rfl hne
      | point _ => simp [length]
      | arc _ _ => simp [length]
    simp only [length] at hlen
    have hia := ha (off + 1) hav (by omega)
    have hib := hb (off + a.length + 2) hbv (by omega)
    constructor
    · intro p hp
      simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hp
      rcases hp with rfl | hp | hp
      · omega
      · exact hia.loop p hp
      · exact hib.loop p hp
    · intro p hp
      have hbnd := mem_toBasePairs_bounds (.arc a b) off hp
      simp only [length] at hbnd
      refine ⟨(), (), ?_, ?_, trivial⟩
      · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)]
      · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega)]
    · intro p hp q hq hne_pq
      simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hp hq
      rcases hp with rfl | hp | hp <;> rcases hq with rfl | hq | hq
      · exact absurd rfl hne_pq
      · have := mem_toBasePairs_bounds a (off + 1) hq; omega
      · have := mem_toBasePairs_bounds b (off + a.length + 2) hq; omega
      · have := mem_toBasePairs_bounds a (off + 1) hp; omega
      · exact hia.disjoint p hp q hq hne_pq
      · have := mem_toBasePairs_bounds a (off + 1) hp
        have := mem_toBasePairs_bounds b (off + a.length + 2) hq
        omega
      · have := mem_toBasePairs_bounds b (off + a.length + 2) hp; omega
      · have := mem_toBasePairs_bounds a (off + 1) hq
        have := mem_toBasePairs_bounds b (off + a.length + 2) hp
        omega
      · exact hib.disjoint p hp q hq hne_pq
    · intro p hp q hq
      simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hp hq
      rcases hp with rfl | hp | hp <;> rcases hq with rfl | hq | hq
      · omega
      · have := mem_toBasePairs_bounds a (off + 1) hq; omega
      · have := mem_toBasePairs_bounds b (off + a.length + 2) hq; omega
      · have := mem_toBasePairs_bounds a (off + 1) hp; omega
      · exact hia.noncrossing p hp q hq
      · have := mem_toBasePairs_bounds a (off + 1) hp
        have := mem_toBasePairs_bounds b (off + a.length + 2) hq
        omega
      · have := mem_toBasePairs_bounds b (off + a.length + 2) hp; omega
      · have := mem_toBasePairs_bounds a (off + 1) hq
        have := mem_toBasePairs_bounds b (off + a.length + 2) hp
        omega
      · exact hib.noncrossing p hp q hq

/-- For every valid dot-bracket diagram $d$, its base-pair set is a secondary structure with
minimum hairpin size $1$ on a uniform sequence of length equal to the length of $d$. -/
theorem toBasePairs_isStructure {d : Diagram} (hv : d.Valid) :
    IsStructure (fun _ _ : Unit => True) 1 (List.replicate d.length ()) (d.toBasePairs 0) :=
  toBasePairs_isStructure_shift d 0 d.length hv (by omega)

/-- For every valid dot-bracket diagram $d$ of length $n$, its base-pair set belongs to the
finite set of RNA secondary structures on $n$ positions with minimum hairpin size $1$. -/
theorem toBasePairs_mem_structures {d : Diagram} {n : ℕ} (hlen : d.length = n) (hv : d.Valid) :
    d.toBasePairs 0 ∈ structures (fun _ _ : Unit => True) 1 (List.replicate n ()) := by
  subst hlen
  exact (mem_structures _ _ _ _).mpr (toBasePairs_isStructure hv)

/-- Two dot-bracket diagrams of the same length that encode the same base-pair set (at the
same initial offset) are equal. -/
theorem toBasePairs_injective_of_length {d₁ d₂ : Diagram} {off : ℕ}
    (hlen : d₁.length = d₂.length) (heq : d₁.toBasePairs off = d₂.toBasePairs off) :
    d₁ = d₂ := by
  induction d₁ generalizing d₂ off with
  | nil =>
    cases d₂ with
    | nil => rfl
    | point _ => simp [length] at hlen
    | arc _ _ => simp [length] at hlen
  | point t₁ ih =>
    cases d₂ with
    | nil => simp [length] at hlen
    | point t₂ =>
      simp only [length, Nat.add_right_cancel_iff] at hlen
      exact congrArg Diagram.point (ih hlen heq)
    | arc a₂ b₂ =>
      have hmem : (off, off + a₂.length + 1) ∈ (Diagram.arc a₂ b₂).toBasePairs off := by
        simp [toBasePairs]
      rw [← heq] at hmem
      have hbnd := mem_toBasePairs_bounds t₁ (off + 1) hmem
      omega
  | arc a₁ b₁ iha ihb =>
    cases d₂ with
    | nil => simp [length] at hlen
    | point t₂ =>
      have hmem : (off, off + a₁.length + 1) ∈ (Diagram.arc a₁ b₁).toBasePairs off := by
        simp [toBasePairs]
      rw [heq] at hmem
      have hbnd := mem_toBasePairs_bounds t₂ (off + 1) hmem
      omega
    | arc a₂ b₂ =>
      have hmem : (off, off + a₁.length + 1) ∈ (Diagram.arc a₂ b₂).toBasePairs off := by
        rw [← heq]; simp [toBasePairs]
      simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hmem
      have hal : a₁.length = a₂.length := by
        rcases hmem with hpair | hmem | hmem
        · have := congrArg Prod.snd hpair; omega
        · have := mem_toBasePairs_bounds a₂ (off + 1) hmem; omega
        · have := mem_toBasePairs_bounds b₂ (off + a₂.length + 2) hmem; omega
      have hbl : b₁.length = b₂.length := by
        simp only [length] at hlen; omega
      have ha_eq : a₁.toBasePairs (off + 1) = a₂.toBasePairs (off + 1) := by
        ext p
        constructor <;> intro hp
        · have h1 := mem_toBasePairs_bounds a₁ (off + 1) hp
          have hmem' : p ∈ (Diagram.arc a₂ b₂).toBasePairs off := by
            rw [← heq]; simp [toBasePairs, hp]
          simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hmem'
          rcases hmem' with rfl | hmem' | hmem'
          · omega
          · exact hmem'
          · have := mem_toBasePairs_bounds b₂ (off + a₂.length + 2) hmem'; omega
        · have h2 := mem_toBasePairs_bounds a₂ (off + 1) hp
          have hmem' : p ∈ (Diagram.arc a₁ b₁).toBasePairs off := by
            rw [heq]; simp [toBasePairs, hp]
          simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hmem'
          rcases hmem' with rfl | hmem' | hmem'
          · omega
          · exact hmem'
          · have := mem_toBasePairs_bounds b₁ (off + a₁.length + 2) hmem'; omega
      have hb_eq : b₁.toBasePairs (off + a₁.length + 2) =
          b₂.toBasePairs (off + a₁.length + 2) := by
        ext p
        constructor <;> intro hp
        · have h1 := mem_toBasePairs_bounds b₁ (off + a₁.length + 2) hp
          have hmem' : p ∈ (Diagram.arc a₂ b₂).toBasePairs off := by
            rw [← heq]; simp [toBasePairs, hp]
          simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hmem'
          rcases hmem' with rfl | hmem' | hmem'
          · omega
          · have := mem_toBasePairs_bounds a₂ (off + 1) hmem'; omega
          · simpa [hal] using hmem'
        · have h2 := mem_toBasePairs_bounds b₂ (off + a₂.length + 2) (by simpa [hal] using hp)
          have hmem' : p ∈ (Diagram.arc a₁ b₁).toBasePairs off := by
            rw [heq]
            simp only [toBasePairs, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inr (by simpa [hal] using hp))
          simp only [toBasePairs, Finset.mem_insert, Finset.mem_union] at hmem'
          rcases hmem' with rfl | hmem' | hmem'
          · omega
          · have := mem_toBasePairs_bounds a₁ (off + 1) hmem'; omega
          · exact hmem'
      rw [iha hal ha_eq, ihb hbl (by simpa [hal] using hb_eq)]

private theorem isStructure_subset {n : ℕ} {P Q : Finset (ℕ × ℕ)}
    (hP : IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) P) (hQP : Q ⊆ P) :
    IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) Q where
  loop p hp := hP.loop p (hQP hp)
  compl p hp := hP.compl p (hQP hp)
  disjoint p hp q hq hne := hP.disjoint p (hQP hp) q (hQP hq) hne
  noncrossing p hp q hq := hP.noncrossing p (hQP hp) q (hQP hq)

private theorem exists_valid_of_isStructure_interval {n : ℕ} (len off : ℕ)
    (P : Finset (ℕ × ℕ))
    (hP : IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) P)
    (hbound : ∀ p ∈ P, off ≤ p.1 ∧ p.2 < off + len) :
    ∃ d : Diagram, d.length = len ∧ d.Valid ∧ d.toBasePairs off = P := by
  induction len using Nat.strong_induction_on generalizing off P with
  | ind len ih =>
    cases len with
    | zero =>
      refine ⟨.nil, rfl, trivial, ?_⟩
      ext p
      simp only [toBasePairs, Finset.notMem_empty, false_iff]
      intro hp
      have := hbound p hp
      have := hP.loop p hp
      omega
    | succ m =>
      classical
      by_cases h0 : ∃ k, (off, k) ∈ P
      · obtain ⟨k, hk⟩ := h0
        have hk_loop := hP.loop _ hk
        have hk_bnd := hbound _ hk
        let len₁ := k - off - 1
        let len₂ := off + m - k
        let P₁ := P.filter (fun p => p.2 < k)
        let P₂ := P.filter (fun p => k < p.1)
        have hP₁ : IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) P₁ :=
          isStructure_subset hP (Finset.filter_subset _ _)
        have hP₂ : IsStructure (fun _ _ : Unit => True) 1 (List.replicate n ()) P₂ :=
          isStructure_subset hP (Finset.filter_subset _ _)
        have hP₁_bnd : ∀ p ∈ P₁, off + 1 ≤ p.1 ∧ p.2 < off + 1 + len₁ := by
          intro p hp
          obtain ⟨hpP, hpk⟩ := Finset.mem_filter.mp hp
          have hb := hbound p hpP
          have hne : (off, k) ≠ p := by rintro rfl; omega
          have hd := hP.disjoint _ hk _ hpP hne
          omega
        have hP₂_bnd : ∀ p ∈ P₂, k + 1 ≤ p.1 ∧ p.2 < k + 1 + len₂ := by
          intro p hp
          obtain ⟨hpP, hpk⟩ := Finset.mem_filter.mp hp
          have hb := hbound p hpP
          omega
        obtain ⟨a, hal, hav, hae⟩ := ih len₁ (by omega) (off + 1) P₁ hP₁ hP₁_bnd
        obtain ⟨b, hbl, hbv, hbe⟩ := ih len₂ (by omega) (k + 1) P₂ hP₂ hP₂_bnd
        have hane : a ≠ .nil := by
          rintro rfl; simp [length] at hal; omega
        refine ⟨.arc a b, by simp [length, hal, hbl]; omega, ⟨hane, hav, hbv⟩, ?_⟩
        have hkey : off + a.length + 1 = k := by omega
        have hkey2 : off + a.length + 2 = k + 1 := by omega
        rw [toBasePairs, hkey, hkey2, hae, hbe]
        ext p
        simp only [Finset.mem_insert, Finset.mem_union, P₁, P₂, Finset.mem_filter]
        constructor
        · rintro (rfl | ⟨hpP, _⟩ | ⟨hpP, _⟩)
          · exact hk
          · exact hpP
          · exact hpP
        · intro hpP
          by_cases hpeq : p = (off, k)
          · exact Or.inl hpeq
          · right
            have hd := hP.disjoint _ hk _ hpP (Ne.symm hpeq)
            have hnc := hP.noncrossing _ hk _ hpP
            have hb := hbound p hpP
            by_cases hlt : p.1 < k
            · left
              exact ⟨hpP, by omega⟩
            · right
              exact ⟨hpP, by omega⟩
      · have hb' : ∀ p ∈ P, off + 1 ≤ p.1 ∧ p.2 < off + 1 + m := by
          intro p hp
          have hb := hbound p hp
          have hne : p.1 ≠ off := by
            intro heq
            exact h0 ⟨p.2, by rwa [← heq]⟩
          omega
        obtain ⟨t, htl, htv, hte⟩ := ih m (by omega) (off + 1) P hP hb'
        exact ⟨.point t, by simp [length, htl], htv, hte⟩

/-- Every RNA secondary structure $P$ on $n$ positions with minimum hairpin size $1$ arises
from a valid dot-bracket diagram of length $n$ via base-pair extraction. -/
theorem exists_valid_of_mem_structures {n : ℕ} {P : Finset (ℕ × ℕ)}
    (hP : P ∈ structures (fun _ _ : Unit => True) 1 (List.replicate n ())) :
    ∃ d : Diagram, d.length = n ∧ d.Valid ∧ d.toBasePairs 0 = P := by
  have hs := (mem_structures _ _ _ _).mp hP
  refine exists_valid_of_isStructure_interval n 0 P hs ?_
  intro p hp
  obtain ⟨_, _, _, hb, _⟩ := hs.compl p hp
  have h2 := (List.getElem?_eq_some_iff.mp hb).1
  simp only [List.length_replicate] at h2
  omega

end Diagram

/-- The finite set of all dot-bracket diagrams of length $n \in \mathbb{N}$ (before enforcing
the minimum hairpin or saturation conditions).

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§1)][jin2012expected]. -/
def diagrams : (n : ℕ) → Finset Diagram
  | 0 => {.nil}
  | n + 1 => ((diagrams n).image Diagram.point) ∪
      (Finset.univ.biUnion fun i : Fin n => (diagrams i.val).biUnion fun a =>
        (diagrams (n - 1 - i.val)).image (Diagram.arc a))
termination_by n => n
decreasing_by all_goals omega

/-- A dot-bracket diagram $d$ belongs to the enumerated set of length-$n$ diagrams if and only
if its length equals $n$. -/
theorem mem_diagrams (d : Diagram) (n : ℕ) : d ∈ diagrams n ↔ d.length = n := by
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    cases n with
    | zero => cases d <;> simp [diagrams, Diagram.length]
    | succ n =>
      rw [diagrams]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨i, a, ha, b, hb, rfl⟩)
        · simpa [Diagram.length] using congrArg Nat.succ ((ih n (by omega) t).mp ht)
        · have hi := i.isLt
          have := (ih i.val (by omega) a).mp ha
          have := (ih (n - 1 - i.val) (by omega) b).mp hb
          simp only [Diagram.length]; omega
      · intro hd
        cases d with
        | nil => simp [Diagram.length] at hd
        | point t =>
          exact Or.inl ⟨t, (ih n (by omega) t).mpr (by simpa [Diagram.length] using hd), rfl⟩
        | arc a b =>
          simp only [Diagram.length] at hd
          have hi : a.length < n := by omega
          exact Or.inr ⟨⟨a.length, hi⟩, a, (ih a.length (by omega) a).mpr rfl,
            b, (ih (n - 1 - a.length) (by omega) b).mpr (by omega), rfl⟩

/-- The finite set of saturated RNA secondary structures (noncrossing partial matchings with
no arc joining adjacent positions, to which no such arc can be added) of length
$n \in \mathbb{N}$.

Source: [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and
Saturated RNA Secondary Structures*][clote2009saturated]. -/
def family (n : ℕ) : Finset Diagram := (diagrams n).filter (fun d => d.saturated)

/-- A dot-bracket diagram $d$ belongs to the family of saturated RNA secondary structures of
length $n$ if and only if $d$ has length $n$ and satisfies the saturation test. -/
@[simp] theorem mem_family {d : Diagram} {n : ℕ} :
    d ∈ family n ↔ d.length = n ∧ d.saturated = true := by
  simp [family, mem_diagrams]

/-- Every saturated RNA secondary structure of length $n$ maps via base-pair extraction into
the finite set of RNA secondary structures on $n$ positions with minimum hairpin size $1$. -/
theorem toBasePairs_mem_structures_of_mem_family {d : Diagram} {n : ℕ} (hd : d ∈ family n) :
    d.toBasePairs 0 ∈ structures (fun _ _ : Unit => True) 1 (List.replicate n ()) := by
  obtain ⟨hlen, hsat⟩ := mem_family.mp hd
  exact Diagram.toBasePairs_mem_structures hlen (Diagram.saturated_iff d |>.mp hsat).1

private theorem witness (n : ℕ) : ∃ d : Diagram, d.length = n ∧ d.saturated = true := by
  match n with
  | 0 => exact ⟨.nil, rfl, rfl⟩
  | 1 => exact ⟨.point .nil, rfl, rfl⟩
  | 2 => exact ⟨.point (.point .nil), rfl, rfl⟩
  | k + 3 =>
    obtain ⟨a, ha, hs⟩ := witness (k + 1)
    have hn : a ≠ .nil := by rintro rfl; simp [Diagram.length] at ha
    exact ⟨.arc a .nil, by simp [Diagram.length, ha], by simp [Diagram.saturated, hn, hs]⟩

/-- For every length $n \in \mathbb{N}$, there is at least one saturated RNA secondary
structure of length $n$. -/
theorem card_family_pos (n : ℕ) : 0 < (family n).card := by
  obtain ⟨d, h⟩ := witness n
  exact Finset.card_pos.mpr ⟨d, mem_family.mpr h⟩

/-- The positive-length ordinary generating function
$S(z) = \sum_{n \ge 1} s_n z^n \in \mathbb{Z}\llbracket z \rrbracket$ of saturated RNA
secondary structures, with constant term $0$.

Source: [P. Clote, E. Kranakis, D. Krizanc, and B. Salvy, *Asymptotics of Canonical and
Saturated RNA Secondary Structures*][clote2009saturated]. -/
noncomputable def series : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((family n).card : ℤ)

/-- The constant coefficient of the positive-length generating function of saturated RNA
secondary structures is $0$. -/
@[simp] theorem coeff_series_zero : PowerSeries.coeff 0 series = 0 := by simp [series]

/-- For every $n \in \mathbb{N}$, the coefficient of $z^{n + 1}$ in the generating function of
saturated RNA secondary structures is the number of saturated structures of length $n + 1$. -/
@[simp] theorem coeff_series_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) series = ((family (n + 1)).card : ℤ) := by simp [series]

/-- The expected Waterman pruning order $\mathbb{E}\,\xi_n$ of a uniformly random saturated RNA
secondary structure of length $n \in \mathbb{N}$.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§§1–2)][jin2012expected]. -/
noncomputable def meanOrder (n : ℕ) : ℝ :=
  ((∑ d ∈ family n, d.erase.pruningOrder : ℕ) : ℝ) / (family n).card

/-- The number of saturated RNA secondary structures of length $n \in \mathbb{N}$ whose
Waterman pruning order is at least $p \in \mathbb{N}$.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§3)][jin2012expected]. -/
def countAtLeast (n p : ℕ) : ℕ :=
  ((family n).filter fun d => p ≤ d.erase.pruningOrder).card

/-- Every saturated RNA secondary structure of length $n$ has pruning order at least $0$. -/
@[simp] theorem countAtLeast_zero (n : ℕ) : countAtLeast n 0 = (family n).card := by
  simp [countAtLeast]

/-- For every length $n \in \mathbb{N}$ and order $p \in \mathbb{N}$, the number of saturated
RNA secondary structures of length $n$ with pruning order equal to $p$ is the difference
between the tail counts at $p$ and at $p + 1$. -/
theorem card_order_eq_sub (n p : ℕ) :
    ((family n).filter fun d => d.erase.pruningOrder = p).card =
      countAtLeast n p - countAtLeast n (p + 1) := by
  let s := (family n).filter fun d => p ≤ d.erase.pruningOrder
  have h := s.card_filter_add_card_filter_not (fun d => d.erase.pruningOrder = p)
  have he : s.filter (fun d => d.erase.pruningOrder = p) =
      (family n).filter (fun d => d.erase.pruningOrder = p) := by
    ext d
    simp only [s, Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro _
    omega
  have ht : s.filter (fun d => ¬d.erase.pruningOrder = p) =
      (family n).filter (fun d => p + 1 ≤ d.erase.pruningOrder) := by
    ext d
    simp only [s, Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro _
    omega
  rw [he, ht] at h
  change _ + countAtLeast n (p + 1) = countAtLeast n p at h
  omega

/-- For every length $n \in \mathbb{N}$ and order $p > n$, no saturated RNA secondary structure
of length $n$ has pruning order at least $p$. -/
theorem countAtLeast_eq_zero_of_lt {n p : ℕ} (h : n < p) : countAtLeast n p = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hd
  have hlen := (mem_family.mp hmem).1
  have he := d.numNodes_erase_le_length
  have ho := d.erase.pruningOrder_le_numNodes
  omega

/-- For every length $n \in \mathbb{N}$, the expected pruning order of a uniformly random
saturated RNA secondary structure of length $n$ equals the sum over $k = 0, \dots, n - 1$ of
the tail counts at $k + 1$ divided by the size of the length-$n$ family. -/
theorem meanOrder_eq_sum_tails (n : ℕ) :
    meanOrder n = ((∑ k ∈ Finset.range n, countAtLeast n (k + 1) : ℕ) : ℝ) / (family n).card := by
  unfold meanOrder
  congr 2
  have H (s : Finset Diagram) (p : ℕ) :
      (s.filter (fun d => p ≤ d.erase.pruningOrder)).card =
        ∑ d ∈ s, if p ≤ d.erase.pruningOrder then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [countAtLeast, H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have ho := d.erase.pruningOrder_le_numNodes
  have he := d.numNodes_erase_le_length
  have hl := (mem_family.mp hd).1
  have hr : ((Finset.range n).filter (fun k => k + 1 ≤ d.erase.pruningOrder)) =
      Finset.range d.erase.pruningOrder := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hr]
  simp

/-- The uniform probability $\mathbb{P}(|\xi_n - \mathbb{E}\,\xi_n| \ge x)$ that the Waterman
pruning order of a uniformly random saturated RNA secondary structure of length
$n \in \mathbb{N}$ deviates from its mean by at least $x \in \mathbb{R}$.

Source: [E. Y. Jin and M. E. Nebel, *The Expected Order of Saturated RNA Secondary Structures*
(§2, Theorem 2.2)][jin2012expected]. -/
noncomputable def deviation (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((family n).filter
    (fun d => x ≤ |(d.erase.pruningOrder : ℝ) - meanOrder n|)).card : ℝ) /
    (family n).card

/-- For every length $n \in \mathbb{N}$, the probability that the pruning order deviates from
its mean by at least $0$ equals $1$. -/
@[simp] theorem deviation_zero (n : ℕ) : deviation n 0 = 1 := by
  simp [deviation, (card_family_pos n).ne']

end Domains.Biology.ComputationalBiology.SaturatedRNAPruning
