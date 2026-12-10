/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Crossing criterion for a combinatorial rectangle.** A subset $S$ of a two-party input
space $X\times Y$ is a rectangle exactly when, for every two points of $S$, the two points
obtained by exchanging their second coordinates belong to $S$ as well. This includes the empty
rectangle.

Source: A. Rao and A. Yehudayoff, *Communication Complexity*, author draft of 2016-02-22,
<https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>, Chapter 1, Lemma 1.5, pp. 18–19. -/
theorem exists_rectangle_iff_crossing {X Y : Type*} (S : Set (X × Y)) :
    (∃ R : Rectangle X Y, R.points = S) ↔
      ∀ p ∈ S, ∀ q ∈ S, (p.1, q.2) ∈ S ∧ (q.1, p.2) ∈ S := by
  constructor
  · rintro ⟨R, rfl⟩ p hp q hq
    exact ⟨⟨hp.1, hq.2⟩, ⟨hq.1, hp.2⟩⟩
  · intro h
    refine ⟨(Prod.fst '' S, Prod.snd '' S), ?_⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
      exact (h p hp q hq).1
    · intro hp
      exact ⟨⟨(x, y), hp, rfl⟩, ⟨(x, y), hp, rfl⟩⟩

end MathlibExt.Computability.CommunicationComplexity
