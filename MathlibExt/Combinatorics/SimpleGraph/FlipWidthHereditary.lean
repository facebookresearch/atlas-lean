/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.FlipWidthCopBound

/-!
# Restriction of flips and uniform bounds

Proved here: pullback along an injection preserves a legal flip. A graph embedding sends
a path to a path of the same length, so the winning relation restricts to the embedded graph.
Defined here: the hereditary closure by graph embeddings. Proved here: passing to this
closure preserves and reflects bounded flip-width.
-/

namespace SimpleGraph

variable {V W : Type*} {G H : SimpleGraph V} {k : ℕ} {r : ℕ∞}

/-- **Pulling a flip back along an injection.**
Let $G,H$ be simple graphs on $V$ with $H$ a $k$-flip of $G$. For an injection from $W$ to $V$,
the pullback of $H$ to $W$ is a $k$-flip of the pullback of $G$.

Sources:
- Proved here.
- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, arXiv:2302.00352 -/
public theorem IsKFlip.comap (h : G.IsKFlip H k) (f : W ↪ V) :
    (G.comap f).IsKFlip (H.comap f) k := by
  obtain ⟨part, t, hs, h⟩ := h
  refine ⟨part ∘ f, t, hs, fun u v => ?_⟩
  simpa only [comap_adj, Function.comp_apply, f.injective.ne_iff] using h (f u) (f v)

private lemma restrict_strategy {old : SimpleGraph V} {x : V} (h : G.FlipWinning r k old x)
    (f : W ↪ V) : ∀ v, x = f v → (G.comap f).FlipWinning r k (old.comap f) v := by
  induction h with
  | @move old x next legal _ ih =>
    rintro v rfl
    refine .move (next.comap f) (legal.comap f) ?_
    intro w ⟨p, hpath, hlen⟩ ⟨z, hz⟩
    let g := Hom.comap f old
    have hinj : Function.Injective g := f.injective
    have hlen' : ((p.map g).length : ℕ∞) ≤ r := (p.length_map g).symm ▸ hlen
    exact ih (f w) ⟨p.map g, hpath.map hinj, hlen'⟩ ⟨f z, hz⟩ w rfl

/-- **Flip-width under a graph embedding.**
If a finite simple graph $H$ embeds into a finite simple graph $G$ by a map preserving and
reflecting adjacency, then the flip-width of $H$ is at most that of $G$ at every radius
$r\in\mathbb N\cup\{\infty\}$.

Source: Proved here. -/
public theorem Embedding.flipWidth_le [Finite V] [Finite W] {H : SimpleGraph W}
    (f : H ↪g G) (r : ℕ∞) : H.flipWidth r ≤ G.flipWidth r := by
  have h := (G.flipWidth_isLeast r).1
  refine (H.flipWidth_isLeast r).2 ⟨h.1, fun w => ?_⟩
  have he : G.comap f.toEmbedding = H := f.comap_eq
  simpa only [he] using restrict_strategy (h.2 (f w)) f.toEmbedding w rfl

end SimpleGraph

namespace MetaMathlibExt.FinGraph

universe u

attribute [local instance] fin

/-- **Hereditary closure.**
A finite graph belongs to the hereditary closure of a class if it admits an embedding that
preserves and reflects adjacency into some graph in the class.

Source: Defined here. -/
@[expose] public def hereditaryClosure (C : Set FinGraph.{u}) : Set FinGraph.{u} :=
  {H | ∃ G ∈ C, Nonempty (H.G ↪g G.G)}

/-- **Bounded flip-width and hereditary closure.**
A class of finite graphs has bounded flip-width if and only if its hereditary closure has
bounded flip-width. Both bounds are uniform over the class at each finite natural radius.

Source: Proved here. -/
public theorem boundedFlipWidth_iff_hereditaryClosure (C : Set FinGraph) :
    BoundedFlipWidth C ↔ BoundedFlipWidth (hereditaryClosure C) := by
  constructor
  · intro h r
    obtain ⟨k, hk⟩ := h r
    refine ⟨k, ?_⟩
    rintro H ⟨G, hG, ⟨f⟩⟩
    exact (f.flipWidth_le r).trans (hk G hG)
  · intro h r
    obtain ⟨k, hk⟩ := h r
    exact ⟨k, fun G hG => hk G ⟨G, hG, ⟨RelEmbedding.refl _⟩⟩⟩

end MetaMathlibExt.FinGraph
