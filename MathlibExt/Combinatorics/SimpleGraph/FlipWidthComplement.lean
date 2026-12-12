/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.FlipWidthCopBound

/-!
# Complement and the initial flip position

Proved here: negating the toggle relation exchanges the two possible base graphs without
changing the target flip. From the complement as initial graph, a positive budget permits
a first move back to the original graph. The two minimum positive budgets are equal.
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

/-- **Complementing the base of a partition flip.**
For simple graphs $G,H$ on the same vertices and a fixed label map, $H$ is a partition flip of
the complement of $G$ if and only if it is a partition flip of $G$.

Source: Proved here. -/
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

/-- **Flip-width of a complement.**
For every finite simple graph and every radius $r\in\mathbb N\cup\{\infty\}$, its complement has
the same flip-width at $r$ as the original graph.

Source: Proved here. -/
@[simp] public theorem flipWidth_compl [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    Gᶜ.flipWidth r = G.flipWidth r := by
  have le (F : SimpleGraph V) : Fᶜ.flipWidth r ≤ F.flipWidth r := by
    obtain ⟨hk, hw⟩ := (F.flipWidth_isLeast r).1
    exact (Fᶜ.flipWidth_isLeast r).2 ⟨hk, start_compl hk hw⟩
  exact le_antisymm (le G) (by simpa only [compl_compl] using le Gᶜ)

end SimpleGraph
