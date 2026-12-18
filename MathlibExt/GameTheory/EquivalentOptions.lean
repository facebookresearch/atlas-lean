/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundy
import MathlibExt.GameTheory.SpragueGrundyZero

/-!
# Matching the options of impartial games

In normal play, replacing the options at the root by representatives of the same contextual
equivalence classes preserves the game up to equivalence. Multiplicities do not matter.
-/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy

/-- **Coverage of options.** Write $G\preceq_{\rm opt} H$ if each move from the start of $G$
can be matched by a move from the start of $H$ such that the games continued from their two
new positions have the same outcome in every disjunctive context. A single reply in $H$ may
match several moves in $G$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §1.9, p. 22, one direction of the option hypothesis in
Lemma 1.8. -/
def OptionsCoveredBy (G H : ImpartialGame) : Prop :=
  ∀ p ∈ G.moves G.start, ∃ q ∈ H.moves H.start, Equiv { G with start := p } { H with start := q }

/-- **Mutual option coverage preserves contextual equivalence.** Suppose the legal moves at
the roots of $G$ and $H$ match in both directions up to equivalence of their continuations.
Then adding any impartial game $K$ gives the same normal-play outcome for $G+K$ and $H+K$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §1.9, Lemma 1.8, p. 22. -/
theorem equiv_of_mutual_option_coverage {G H : ImpartialGame}
    (hGH : OptionsCoveredBy G H) (hHG : OptionsCoveredBy H G) : Equiv G H := by
  apply (impartialGame_equiv_iff_isP_gameSum G H).mpr
  apply (isP_iff _ _).mpr
  intro s hs hP
  rcases (mem_gameSum_moves_iff G H _ _ s).mp hs with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨q, hq, he⟩ := hGH p hp
    have hreply := (mem_gameSum_moves_iff G H p H.start (p, q)).mpr (Or.inr ⟨q, hq, rfl⟩)
    exact (isP_iff _ _).mp hP _ hreply
      ((impartialGame_equiv_iff_isP_gameSum { G with start := p } { H with start := q }).mp he)
  · obtain ⟨p, hp, he⟩ := hHG q hq
    have hreply := (mem_gameSum_moves_iff G H G.start q (p, q)).mpr (Or.inl ⟨p, hp, rfl⟩)
    exact (isP_iff _ _).mp hP _ hreply
      ((impartialGame_equiv_iff_isP_gameSum { G with start := p } { H with start := q }).mp
        fun K => (he K).symm)

/-- **Equivalence need not match options.** If $G$ starts with a legal move, $G+G$ is
equivalent to the empty Nim heap, but at least one move in $G+G$ lacks a matching move in
that heap.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §1.9, p. 22, counterexample following Lemma 1.8; the
nonterminal hypothesis on $G$ is explicit. -/
theorem double_equiv_zero_not_optionsCoveredBy (G : ImpartialGame)
    (hm : (G.moves G.start).Nonempty) :
    Equiv (gameSum G G) (nimHeap 0) ∧ ¬ OptionsCoveredBy (gameSum G G) (nimHeap 0) := by
  have hP : IsP (gameSum G G) (G.start, G.start) :=
    (impartialGame_equiv_iff_isP_gameSum G G).mp fun _ => Iff.rfl
  obtain ⟨n, hn⟩ := sprague_grundy (gameSum G G)
  obtain rfl := (isP_start_iff_of_equiv_nimHeap _ n hn).mp hP
  refine ⟨hn, fun h => ?_⟩
  obtain ⟨p, hp⟩ := hm
  have hleft := (mem_gameSum_moves_iff G G G.start G.start (p, G.start)).mpr (Or.inl ⟨p, hp, rfl⟩)
  obtain ⟨q, hq, _⟩ := h _ hleft
  exact Nat.not_lt_zero q.val (Finset.mem_filter.mp hq).2

end MetaMathlibExt.SpragueGrundy
