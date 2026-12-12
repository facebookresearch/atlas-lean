/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Pruning order of saturated noncrossing partial matchings

A diagram is read from left to right. An arc encloses its first subdiagram and precedes its
second; the syntax therefore enforces disjoint endpoints and forbids crossings. Saturation
also forbids empty arcs and requires that no two free, nonadjacent positions can be joined.
Erasing free points leaves an ordered forest. One round deletes the maximal chain-shaped
subtrees in parallel, not merely the leaves and not every unary vertex.

Source: Emma Yu Jin and Markus E. Nebel, *The Expected Order of Saturated RNA Secondary
Structures*, ANALCO (2012), 84–91, §§1–3, doi:10.1137/1.9781611973020.11.
-/

namespace NoncrossingPruning

/-- A balanced bracket forest: `node a b` is `(a)b`. In particular, `b` is a list of
siblings, not another child of the first root. -/
inductive Forest where
  | nil
  | node (children siblings : Forest)
  deriving DecidableEq

namespace Forest

/-- Number of bracket pairs. -/
def nodes : Forest → ℕ
  | .nil => 0
  | .node a b => a.nodes + b.nodes + 1

/-- Whether the whole forest is a single unary chain, allowing the empty chain. -/
def isChain : Forest → Bool
  | .nil => true
  | .node a .nil => a.isChain
  | .node _ (.node ..) => false

/-- One simultaneous deletion of maximal blocks of `k` opens followed by `k` closes.
A root is deleted with its entire subtree precisely when its children form a chain.
A surviving root cannot be tested again in the same round. -/
def prune : Forest → Forest
  | .nil => .nil
  | .node a b => if a.isChain then b.prune else .node a.prune b.prune

private theorem prune_bounds (f : Forest) :
    f.prune.nodes ≤ f.nodes ∧ (f ≠ .nil → f.prune.nodes < f.nodes) := by
  induction f with
  | nil => simp [prune, nodes]
  | node a b ha hb =>
    by_cases h : a.isChain = true
    · simp [prune, h, nodes]; omega
    · have hn : a ≠ .nil := by rintro rfl; exact h rfl
      have := ha.2 hn
      simp [prune, h, nodes]; omega

/- Every nonempty forest loses at least one pair in one round. -/
theorem nodes_prune_lt (f : Forest) (hf : f ≠ .nil) : f.prune.nodes < f.nodes :=
  (prune_bounds f).2 hf

/-- Number of parallel pruning rounds until the forest is empty. -/
def order (f : Forest) : ℕ :=
  match f with
  | .nil => 0
  | .node a b => order (prune (.node a b)) + 1
termination_by f.nodes
decreasing_by exact nodes_prune_lt _ (by simp)

@[simp] theorem order_nil : order .nil = 0 := by rw [order]

theorem order_eq_succ_of_ne_nil {f : Forest} (h : f ≠ .nil) :
    f.order = f.prune.order + 1 := by cases f <;> simp_all [order]

/- There are at most as many rounds as bracket pairs. -/
theorem order_le_nodes (f : Forest) : f.order ≤ f.nodes := by
  by_cases h : f = .nil
  · subst f; simp [nodes]
  · rw [order_eq_succ_of_ne_nil h]
    have := order_le_nodes f.prune
    have := nodes_prune_lt f h
    omega
termination_by f.nodes
decreasing_by exact nodes_prune_lt _ h

end Forest

/-- Dot-bracket diagrams before excluding adjacent endpoints: `point t` is a free point
followed by `t`; `arc a b` encloses `a` and is followed by `b`. The decomposition at the
first position is unique. -/
inductive Diagram where
  | nil
  | point (tail : Diagram)
  | arc (inside tail : Diagram)
  deriving DecidableEq

namespace Diagram

/-- Number of ordered positions, counting both endpoints of each arc. -/
def length : Diagram → ℕ
  | .nil => 0
  | .point t => t.length + 1
  | .arc a b => a.length + b.length + 2

/-- Zero-based positions of the free points not enclosed by an arc of this diagram. -/
def exposed : Diagram → List ℕ
  | .nil => []
  | .point t => 0 :: t.exposed.map (· + 1)
  | .arc a b => b.exposed.map (· + (a.length + 2))

/-- Validity and maximality. At a free first point, precisely the exposed free points of
the tail are reachable without a crossing; only index zero of that tail is too close to
join. An existing arc separates its interior from its suffix, and must be nonempty. -/
def saturated : Diagram → Bool
  | .nil => true
  | .point t => t.saturated && t.exposed.all (· == 0)
  | .arc a b => a != .nil && a.saturated && b.saturated

/-- Juxtaposition of diagrams at the same nesting level. -/
def append : Diagram → Diagram → Diagram
  | .nil, b => b
  | .point t, b => .point (t.append b)
  | .arc a t, b => .arc a (t.append b)

/-- All existing arcs skip at least one position. -/
def Valid : Diagram → Prop
  | .nil => True
  | .point t => t.Valid
  | .arc a b => a ≠ .nil ∧ a.Valid ∧ b.Valid

/-- Insert one noncrossing arc between previously free, nonadjacent endpoints.
The first constructor changes `.u.v` to `(u)v` at the current level; the others locate
this change inside an otherwise unchanged diagram. -/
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

/- The recursive saturation test is exactly validity and maximality under adding one arc. -/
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

/-- Forget the free points but keep the matched parentheses and their order. -/
def erase : Diagram → Forest
  | .nil => .nil
  | .point t => t.erase
  | .arc a b => .node a.erase b.erase

theorem nodes_erase_le_length (d : Diagram) : d.erase.nodes ≤ d.length := by
  induction d with
  | nil => rfl
  | point t ht => simp only [erase, length]; omega
  | arc a b ha hb => simp only [erase, Forest.nodes, length]; omega

end Diagram

/-- All dot-bracket diagrams of the given length. In the arc case `i` is the interior
length; the two endpoints and the length of the suffix account for the remaining positions. -/
def diagrams : (n : ℕ) → Finset Diagram
  | 0 => {.nil}
  | n + 1 => ((diagrams n).image Diagram.point) ∪
      (Finset.univ.biUnion fun i : Fin n => (diagrams i.val).biUnion fun a =>
        (diagrams (n - 1 - i.val)).image (Diagram.arc a))
termination_by n => n
decreasing_by all_goals omega

/- This enumeration omits no diagram and has no extraneous lengths. -/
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

/-- The finite uniform sample space: one element per saturated ordered diagram, no weights. -/
def family (n : ℕ) : Finset Diagram := (diagrams n).filter (fun d => d.saturated)

@[simp] theorem mem_family {d : Diagram} {n : ℕ} :
    d ∈ family n ↔ d.length = n ∧ d.saturated = true := by
  simp [family, mem_diagrams]

private theorem witness (n : ℕ) : ∃ d : Diagram, d.length = n ∧ d.saturated = true := by
  match n with
  | 0 => exact ⟨.nil, rfl, rfl⟩
  | 1 => exact ⟨.point .nil, rfl, rfl⟩
  | 2 => exact ⟨.point (.point .nil), rfl, rfl⟩
  | k + 3 =>
    obtain ⟨a, ha, hs⟩ := witness (k + 1)
    have hn : a ≠ .nil := by rintro rfl; simp [Diagram.length] at ha
    exact ⟨.arc a .nil, by simp [Diagram.length, ha], by simp [Diagram.saturated, hn, hs]⟩

/- The denominator of every finite counting probability is strictly positive. -/
theorem card_family_pos (n : ℕ) : 0 < (family n).card := by
  obtain ⟨d, h⟩ := witness n
  exact Finset.card_pos.mpr ⟨d, mem_family.mpr h⟩

/-- Counting series over the integers. The empty diagram is not a term of the source's
positive-length generating function. -/
noncomputable def series : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else ((family n).card : ℤ)

@[simp] theorem coeff_series_zero : PowerSeries.coeff 0 series = 0 := by simp [series]

@[simp] theorem coeff_series_succ (n : ℕ) :
    PowerSeries.coeff (n + 1) series = ((family (n + 1)).card : ℤ) := by simp [series]

/-- Expected pruning order, as a finite arithmetic mean. -/
noncomputable def meanOrder (n : ℕ) : ℝ :=
  ((∑ d ∈ family n, d.erase.order : ℕ) : ℝ) / (family n).card

/-- The numerator for the uniform probability of order at least `p`. -/
def countAtLeast (n p : ℕ) : ℕ := ((family n).filter fun d => p ≤ d.erase.order).card

@[simp] theorem countAtLeast_zero (n : ℕ) : countAtLeast n 0 = (family n).card := by
  simp [countAtLeast]

/- The numerator of the uniform point probability at `p` is the difference of two
successive tail counts. -/
theorem card_order_eq_sub (n p : ℕ) :
    ((family n).filter fun d => d.erase.order = p).card =
      countAtLeast n p - countAtLeast n (p + 1) := by
  let s := (family n).filter fun d => p ≤ d.erase.order
  have h := s.card_filter_add_card_filter_not (fun d => d.erase.order = p)
  have he : s.filter (fun d => d.erase.order = p) =
      (family n).filter (fun d => d.erase.order = p) := by
    ext d
    simp only [s, Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro _
    omega
  have ht : s.filter (fun d => ¬d.erase.order = p) =
      (family n).filter (fun d => p + 1 ≤ d.erase.order) := by
    ext d
    simp only [s, Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro _
    omega
  rw [he, ht] at h
  change _ + countAtLeast n (p + 1) = countAtLeast n p at h
  omega

/- All orders lie in the finite range used for the tail-sum identity. -/
theorem countAtLeast_eq_zero_of_lt {n p : ℕ} (h : n < p) : countAtLeast n p = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp hd
  have hlen := (mem_family.mp hmem).1
  have he := d.nodes_erase_le_length
  have ho := d.erase.order_le_nodes
  omega

/- The tail-sum expression for the finite mean. In the source's notation the summand's
numerator is `[zⁿ]Sₚ` at positive `n`, with `p = k + 1`; terms beyond `p = n` vanish. -/
theorem meanOrder_eq_sum_tails (n : ℕ) :
    meanOrder n = ((∑ k ∈ Finset.range n, countAtLeast n (k + 1) : ℕ) : ℝ) / (family n).card := by
  unfold meanOrder
  congr 2
  have H (s : Finset Diagram) (p : ℕ) :
      (s.filter (fun d => p ≤ d.erase.order)).card =
        ∑ d ∈ s, if p ≤ d.erase.order then 1 else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp_rw [countAtLeast, H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have ho := d.erase.order_le_nodes
  have he := d.nodes_erase_le_length
  have hl := (mem_family.mp hd).1
  have hr : ((Finset.range n).filter (fun k => k + 1 ≤ d.erase.order)) =
      Finset.range d.erase.order := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hr]
  simp

/-- Probability of a deviation at least `x` from the actual finite mean. -/
noncomputable def deviation (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((family n).filter (fun d => x ≤ |(d.erase.order : ℝ) - meanOrder n|)).card : ℝ) /
    (family n).card

@[simp] theorem deviation_zero (n : ℕ) : deviation n 0 = 1 := by
  simp [deviation, (card_family_pos n).ne']

end NoncrossingPruning
