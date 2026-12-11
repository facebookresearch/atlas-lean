/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.FlipWidthCopBound

/-!
# Complementation preserves flip-width

Complementing the original graph changes neither the available flips nor a continuation game
with the same current graph. It does change the graph in which the runner makes the first move.
The flipper can announce the original graph in one round, so a winning strategy against every
initial runner position still suffices, without any assumption about that first path.
-/

namespace SimpleGraph

variable {V P : Type*} {G H : SimpleGraph V} {k : ℕ} {r : ℕ∞}

private lemma complement_toggle {part : V → P} (h : G.IsPartitionFlip H part) :
    Gᶜ.IsPartitionFlip H part := by
  obtain ⟨t, hs, h⟩ := h
  refine ⟨fun a b => ¬t a b, ⟨fun a b hn ht => hn (hs.symm b a ht)⟩, ?_⟩
  intro x y
  rw [h, compl_adj]
  by_cases hxy : x = y <;> simp [hxy]
  tauto

/-- **Complementary graphs allow the same partition flips.** Fix any labelling of the vertices
of a simple graph $G$. A graph $H$ on the same vertices is a flip of $G$ for this labelling if
and only if it is a flip of the complement for the same labelling.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§2 and §2.1, p. 3](https://arxiv.org/pdf/2306.15206v3#page=3),
for commuting involutive pair flips of a finite partition. The equivalence for a fixed labelling
on arbitrary vertex types is not stated there and is proved here. -/
public theorem isPartitionFlip_compl_left_iff (part : V → P) :
    Gᶜ.IsPartitionFlip H part ↔ G.IsPartitionFlip H part :=
  ⟨fun h => by simpa only [compl_compl] using complement_toggle h, complement_toggle⟩

private lemma legal_compl (h : G.IsKFlip H k) : Gᶜ.IsKFlip H k := by
  obtain ⟨part, hp⟩ := h
  exact ⟨part, complement_toggle hp⟩

private lemma rebase {old : SimpleGraph V} {v : V} (h : G.FlipWinning r k old v) :
    Gᶜ.FlipWinning r k old v := by
  induction h with
  | move next legal _ ih => exact .move next (legal_compl legal) ih

private lemma reset (G : SimpleGraph V) (hk : 1 ≤ k) : Gᶜ.IsKFlip G k := by
  apply legal_compl
  refine ⟨fun _ => ⟨0, hk⟩, fun _ _ => False, ⟨fun _ _ h => h⟩, fun x y => ?_⟩
  simpa using (fun h : G.Adj x y => h.ne)

private lemma start_compl (hk : 1 ≤ k) (h : ∀ v, G.FlipWinning r k G v) :
    ∀ v, Gᶜ.FlipWinning r k Gᶜ v :=
  fun _ => .move G (reset G hk) (fun w _ _ => rebase (h w))

/-- **Flip-width is unchanged by graph complementation.** For every finite simple graph $G$ and
radius $r\in\mathbb N\cup\{\infty\}$, including zero, $G$ and its complement have equal
radius-$r$ flip-width.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§1, p. 2](https://arxiv.org/pdf/2306.15206v3#page=2),
for equality of the widths of a finite graph and its complement at positive finite radius or
infinite radius. The extension to radius zero is not stated there and is proved here. -/
@[simp] public theorem flipWidth_compl [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    Gᶜ.flipWidth r = G.flipWidth r := by
  have le (F : SimpleGraph V) : Fᶜ.flipWidth r ≤ F.flipWidth r := by
    obtain ⟨hk, hw⟩ := (F.flipWidth_isLeast r).1
    exact (Fᶜ.flipWidth_isLeast r).2 ⟨hk, start_compl hk hw⟩
  exact le_antisymm (le G) (by simpa only [compl_compl] using le Gᶜ)

end SimpleGraph
