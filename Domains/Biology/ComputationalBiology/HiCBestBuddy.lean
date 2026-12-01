/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Sym.Sym2

/-!
# Best-buddy edge weights for Hi-C scaffold graphs

A Hi-C scaffold graph has the ends of the contigs as nodes, two per contig (the halves on either
side of its midpoint). The edge between ends `u` and `v` of different contigs has the normalized
Hi-C weight `W(u, v) = N(u, v) / (C(u) + C(v))`, where `N(u, v)` counts the Hi-C read pairs with
one read on each end and `C(u)` counts the restriction-enzyme cut sites on the contig carrying
`u`. Its best-buddy weight `BB(u, v)` divides `W(u, v)` by the largest weight of the other edges
at `u` or `v`. Only edges with `BB(u, v) > 1` are retained: such an edge is strictly heavier than
every other edge at either end, so the retained edges form a matching. If the largest and
second-largest incident weights are stored at each node, each best-buddy weight takes a constant
number of operations, and all of them `O(|E|)` operations.

## Main definitions and results

* `bestBuddyWeight`: the best-buddy weight of the edge between two contig ends.
* `bestBuddyWeight_spec`: a retained edge is the unique heaviest edge at both of its ends, the
  retained edges form a matching, and, from the stored largest and second-largest incident
  weights, the best-buddy weights of a list `E` of edges are computed with `4 * E.length`
  operations.

## References

* J. Ghurye, A. Rhie, B. P. Walenz et al., "Integrating Hi-C links with assembly graphs for
  chromosome-scale assembly", *PLoS Computational Biology* 15 (2019), e1007273, Methods,
  "Scaffold graph construction". https://doi.org/10.1371/journal.pcbi.1007273
-/

namespace Domains.Biology.ComputationalBiology.HiCBestBuddy

open Cslib.Algorithms.Lean

variable {κ V : Type*}

/-- **Best-buddy edge weights for Hi-C scaffold graphs** (Ghurye et al. 2019, Methods, "Scaffold
graph construction"). Represent each contig by two nodes, its beginning `B` and end `E` (the halves
of the contig on either side of its midpoint): the contig ends form a type `V`, and `contig u : κ`
is the contig carrying the end `u` (nothing here uses that each contig has two ends). For ends
`u`, `v` of different contigs let `N s(u, v)` be the number of Hi-C read pairs with one read on
each, and let `C (contig u)` be the number of restriction-enzyme cut sites on the contig carrying
`u`. The normalized Hi-C weight is

`W(u, v) = N s(u, v) / (C (contig u) + C (contig v))`,

defined when `C (contig u) + C (contig v) > 0`; Lean's `x / 0 = 0` makes it `0` otherwise. The
best-buddy weight of the edge `{u, v}` is its weight relative to the strongest competing edge at
either endpoint,

`BB(u, v) = W(u, v) / max {W(x, y) | {x, y} ≠ {u, v}, {x, y} ∩ {u, v} ≠ ∅}`,

the maximum over the edges `{x, y}` between ends of different contigs (`contig x ≠ contig y`)
other than `{u, v}` (`s(x, y) ≠ s(u, v)`) that meet it (`x ∈ s(u, v) ∨ y ∈ s(u, v)`); the
definition divides by the supremum of these competing weights. `BB(u, v)` is defined when this
maximum exists and is positive; for finitely many ends, that is exactly when some competing edge at
`u` or `v` has positive weight. The source does not specify the remaining case: when no competing
edge has positive weight, the supremum is `0`, and Lean's `x / 0 = 0` gives `BB(u, v) = 0`. Only
edges with `BB(u, v) > 1` are retained. `bestBuddyWeight_spec` proves that a retained edge is the
unique heaviest edge incident to both `u` and `v`, so that the retained edges form a matching, and
that, if the largest and second-largest incident weights are stored at each node, all best-buddy
weights are computed in `O(|E|)` time. -/
@[expose] public noncomputable def bestBuddyWeight (contig : V → κ) (N : Sym2 V → ℕ) (C : κ → ℕ)
    (u v : V) : ℝ :=
  N s(u, v) / (C (contig u) + C (contig v)) /
    sSup {w | ∃ x y, contig x ≠ contig y ∧ s(x, y) ≠ s(u, v) ∧ (x ∈ s(u, v) ∨ y ∈ s(u, v)) ∧
      (N s(x, y) : ℝ) / (C (contig x) + C (contig y)) = w}

/-- **Retained best-buddy edges form a matching and are computed in linear time** (Ghurye et al.
2019, Methods, "Scaffold graph construction"). Let the contig ends form a type `V`, with
`contig u : κ` the contig carrying the end `u`; let `N s(u, v)` be the number of Hi-C read pairs
with one read on each of the ends `u` and `v`, `C k` the number of cut sites on the contig `k`,
and `W x y = N s(x, y) / (C (contig x) + C (contig y))` the normalized Hi-C weight. Then:

1. a retained edge is the unique heaviest edge incident to both of its ends: if `u` and `v` lie
   on different contigs and `1 < bestBuddyWeight contig N C u v`, then `W x y < W u v` for every
   other edge `{x, y} ≠ {u, v}` between ends of different contigs that meets `{u, v}`;
2. hence the retained edges form a matching: two different retained edges `{u, v}` and `{x, y}`
   share no end;
3. if the largest and second-largest incident weights are stored at each node, all best-buddy
   weights are computed in `O(|E|)` time. Precisely, let `m₁ u` be the largest weight `W u y` of
   an edge at `u` (one to an end `y` of another contig), attained at an end `a`, and `m₂ u` the
   largest weight of the other edges at `u`, those to ends `y ≠ a`. For a list `E` of edges
   between ends of different contigs, evaluate for each `(u, v)` in `E`
   `W u v / max (if W u v = m₁ u then m₂ u else m₁ u) (if W u v = m₁ v then m₂ v else m₁ v)`,
   charging `4` operations for its two comparisons with stored maxima, its maximum and its
   division, and reading the weight and the stored values for free. In the cost monad `TimeM`,
   this returns the best-buddy weights of the edges of `E` with `4 * E.length` operations. -/
public theorem bestBuddyWeight_spec (contig : V → κ) (N : Sym2 V → ℕ) (C : κ → ℕ)
    (W : V → V → ℝ) (hW : ∀ x y, W x y = N s(x, y) / (C (contig x) + C (contig y))) :
    (∀ u v, contig u ≠ contig v → 1 < bestBuddyWeight contig N C u v →
      ∀ x y, contig x ≠ contig y → s(x, y) ≠ s(u, v) → (x ∈ s(u, v) ∨ y ∈ s(u, v)) →
        W x y < W u v) ∧
    (∀ u v x y, contig u ≠ contig v → contig x ≠ contig y →
      1 < bestBuddyWeight contig N C u v → 1 < bestBuddyWeight contig N C x y →
      s(x, y) ≠ s(u, v) → ∀ z ∈ s(u, v), z ∉ s(x, y)) ∧
    ∀ m₁ m₂ : V → ℝ, (∀ u, IsGreatest {w | ∃ y, contig y ≠ contig u ∧ W u y = w} (m₁ u) ∧
        ∃ a, contig a ≠ contig u ∧ W u a = m₁ u ∧
          IsGreatest {w | ∃ y, y ≠ a ∧ contig y ≠ contig u ∧ W u y = w} (m₂ u)) →
      ∀ E : List (V × V), (∀ e ∈ E, contig e.1 ≠ contig e.2) →
        E.mapM (fun e ↦ do
            TimeM.tick 4
            pure (W e.1 e.2 / max (if W e.1 e.2 = m₁ e.1 then m₂ e.1 else m₁ e.1)
              (if W e.1 e.2 = m₁ e.2 then m₂ e.2 else m₁ e.2)) : V × V → TimeM ℕ ℝ) =
          ⟨E.map fun e ↦ bestBuddyWeight contig N C e.1 e.2, 4 * E.length⟩ := by
  -- `S u v` is the set of competing weights of the edge `{u, v}`.
  set S : V → V → Set ℝ := fun u v ↦ {w | ∃ x y, contig x ≠ contig y ∧ s(x, y) ≠ s(u, v) ∧
    (x ∈ s(u, v) ∨ y ∈ s(u, v)) ∧ W x y = w} with hS
  have hBB (u v : V) : bestBuddyWeight contig N C u v = W u v / sSup (S u v) := by
    simp only [bestBuddyWeight, hS, hW]
  have hW0 (x y : V) : 0 ≤ W x y := by
    rw [hW]
    positivity
  have hWs (x y : V) : W x y = W y x := by
    rw [hW, hW, Sym2.eq_swap, add_comm]
  -- A retained edge is heavier than each of its competitors.
  have key (u v : V) (h : 1 < bestBuddyWeight contig N C u v) : ∀ w ∈ S u v, w < W u v := by
    intro w hw
    rw [hBB] at h
    have h0 : 0 ≤ sSup (S u v) := Real.sSup_nonneg fun w ⟨x, y, _, _, _, hxy⟩ ↦ hxy ▸ hW0 x y
    have hpos : 0 < sSup (S u v) := by
      refine h0.lt_of_ne fun h' ↦ ?_
      rw [← h', div_zero] at h
      exact absurd h (by norm_num)
    have hbdd : BddAbove (S u v) := by
      by_contra hb
      rw [Real.sSup_of_not_bddAbove hb] at hpos
      exact lt_irrefl 0 hpos
    exact (le_csSup hbdd hw).trans_lt ((one_lt_div hpos).1 h)
  refine ⟨fun u v _ h x y hxy hne hmem ↦ key u v h _ ⟨x, y, hxy, hne, hmem, rfl⟩, ?_, ?_⟩
  · intro u v x y huv hxy hu hx hne z hz hz'
    refine lt_asymm (key u v hu (W x y) ⟨x, y, hxy, hne, ?_, rfl⟩)
      (key x y hx (W u v) ⟨u, v, huv, Ne.symm hne, ?_, rfl⟩)
    · rcases Sym2.mem_iff.1 hz' with rfl | rfl
      exacts [Or.inl hz, Or.inr hz]
    · rcases Sym2.mem_iff.1 hz with rfl | rfl
      exacts [Or.inl hz', Or.inr hz']
  intro m₁ m₂ hm E hE
  -- From the stored values at `u`, the largest weight of the edges at `u` other than `{u, v}`.
  have hr (u v : V) (hv : contig v ≠ contig u) :
      IsGreatest {w | ∃ y, y ≠ v ∧ contig y ≠ contig u ∧ W u y = w}
        (if W u v = m₁ u then m₂ u else m₁ u) := by
    obtain ⟨⟨-, h₁⟩, a, ha, hWa, h₂⟩ := hm u
    split_ifs with hvm
    · by_cases hav : a = v
      · subst hav
        exact h₂
      have hle : W u v ≤ m₂ u := h₂.2 ⟨v, Ne.symm hav, hv, rfl⟩
      obtain ⟨y, -, hy, hWy⟩ := h₂.1
      have hge : m₂ u ≤ m₁ u := h₁ ⟨y, hy, hWy⟩
      refine ⟨⟨a, hav, ha, by linarith⟩, fun w ⟨y, _, hy, hw⟩ ↦ ?_⟩
      exact (h₁ ⟨y, hy, hw⟩).trans (by linarith)
    · refine ⟨⟨a, fun hav ↦ hvm ?_, ha, hWa⟩, fun w ⟨y, _, hy, hw⟩ ↦ h₁ ⟨y, hy, hw⟩⟩
      rw [← hav, hWa]
  -- The competing weights of an edge are those at either end, other than its own.
  have hmax (u v : V) (huv : contig u ≠ contig v) :
      bestBuddyWeight contig N C u v = W u v / max (if W u v = m₁ u then m₂ u else m₁ u)
        (if W u v = m₁ v then m₂ v else m₁ v) := by
    have hne : u ≠ v := fun h ↦ huv (h ▸ rfl)
    have hu := hr u v (Ne.symm huv)
    have hv := hr v u huv
    rw [hWs v u] at hv
    rw [hBB]
    congr 1
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · rcases max_choice (if W u v = m₁ u then m₂ u else m₁ u)
        (if W u v = m₁ v then m₂ v else m₁ v) with h | h <;> rw [h]
      · obtain ⟨y, hyv, hy, hWy⟩ := hu.1
        refine ⟨u, y, Ne.symm hy, fun h' ↦ ?_, Or.inl (Sym2.mem_mk_left _ _), hWy⟩
        rcases Sym2.eq_iff.1 h' with ⟨-, h'⟩ | ⟨h', -⟩
        exacts [hyv h', hne h']
      · obtain ⟨y, hyu, hy, hWy⟩ := hv.1
        refine ⟨v, y, Ne.symm hy, fun h' ↦ ?_, Or.inl (Sym2.mem_mk_right _ _), hWy⟩
        rcases Sym2.eq_iff.1 h' with ⟨h', -⟩ | ⟨-, h'⟩
        exacts [hne h'.symm, hyu h']
    · rintro w ⟨x, y, hxy, hne', hmem, rfl⟩
      rcases hmem with hx | hy
      · rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact le_max_of_le_left (hu.2 ⟨y, fun h ↦ hne' (by rw [h]), Ne.symm hxy, rfl⟩)
        · exact le_max_of_le_right
            (hv.2 ⟨y, fun h ↦ hne' (by rw [h, Sym2.eq_swap]), Ne.symm hxy, rfl⟩)
      · rcases Sym2.mem_iff.1 hy with rfl | rfl
        · rw [hWs x]
          exact le_max_of_le_left
            (hu.2 ⟨x, fun h ↦ hne' (by rw [h, Sym2.eq_swap]), hxy, rfl⟩)
        · rw [hWs x]
          exact le_max_of_le_right (hv.2 ⟨x, fun h ↦ hne' (by rw [h]), hxy, rfl⟩)
  -- Each edge costs `4` operations.
  have hmap (L : List (V × V)) :
      L.mapM (fun e ↦ do
          TimeM.tick 4
          pure (W e.1 e.2 / max (if W e.1 e.2 = m₁ e.1 then m₂ e.1 else m₁ e.1)
            (if W e.1 e.2 = m₁ e.2 then m₂ e.2 else m₁ e.2)) : V × V → TimeM ℕ ℝ) =
        ⟨L.map fun e ↦ W e.1 e.2 / max (if W e.1 e.2 = m₁ e.1 then m₂ e.1 else m₁ e.1)
          (if W e.1 e.2 = m₁ e.2 then m₂ e.2 else m₁ e.2), 4 * L.length⟩ := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [List.mapM_cons, ih]
      ext <;> simp
      ring
  rw [hmap, List.map_congr_left fun e he ↦ (hmax e.1 e.2 (hE e he)).symm]

end Domains.Biology.ComputationalBiology.HiCBestBuddy
