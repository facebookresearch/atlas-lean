/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.FlipWidthCopBound

/-!
# Flip-width of induced subgraphs

Restrict each graph announced by the flipper, not merely the original graph. A runner path in
one of these restrictions maps injectively to a path of the same length in the preceding host
graph. This transfers an entire winning strategy without changing either the radius or the
part budget.
-/

namespace SimpleGraph

variable {V W : Type*} {G H : SimpleGraph V} {k : ℕ} {r : ℕ∞}

/-- **Restricting a flip to an induced subgraph.** If $H$ is a $k$-flip of $G$, their restrictions
to the image of any vertex injection, pulled back along that injection, are again related by a
$k$-flip.

Source: K. Drabik, M. Dumas, N. Mählmann, W. Przybyszewski and S. Toruńczyk, *Flips and
Merge-Width in Sparse Graphs*,
[§2, Lemma 2.1(3), p. 6](https://arxiv.org/pdf/2602.12926v2#page=6),
for restricting a $k$-flip to the same vertex subset in both graphs. The pullback formulation
for arbitrary injections and vertex types is not stated there and is proved here. -/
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

/-- **Flip-width does not increase on induced subgraphs.** If the finite simple graph $H$ embeds
as an induced subgraph of $G$, its radius-$r$ flip-width is at most that of $G$ for every
$r\in\mathbb N\cup\{\infty\}$, including zero.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§1, p. 2](https://arxiv.org/pdf/2306.15206v3#page=2),
for monotonicity on induced subgraphs at positive finite radius or infinite radius. The
extension to radius zero is not stated there and is proved here. -/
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

/-- **Hereditary closure of a class of finite graphs.** The hereditary closure consists of the
finite simple graphs admitting an induced embedding into some member of the class.

Source: H. Hatami and P. Hatami, *The Implicit Graph Conjecture is False*,
[§1, p. 2](https://arxiv.org/pdf/2111.13198v2#page=2),
for closure under induced subgraphs up to graph isomorphism. -/
@[expose] public def hereditaryClosure (C : Set FinGraph.{u}) : Set FinGraph.{u} :=
  {H | ∃ G ∈ C, Nonempty (H.G ↪g G.G)}

/-- **Bounded flip-width is preserved and reflected by hereditary closure.** A class of finite
simple graphs has bounded flip-width if and only if its hereditary closure does, with bounds
at each finite radius.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§1, pp. 1–2](https://arxiv.org/pdf/2306.15206v3#page=1),
for the per-radius class bound and induced-subgraph monotonicity at positive radii. The
equivalence for the hereditary closure, with radius zero included, is not stated there and is
proved here. -/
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
