/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.Data.Nat.Nth

/-! # Ordinal sums of finite impartial games -/

@[expose] public section

namespace MetaMathlibExt.SpragueGrundy

/-- **Nimber of a position.** In a finite impartial game $G$ under normal play (no legal move
means a loss), the nimber $\Gamma(p)$ of a position $p$ is the unique natural number $n$ such
that $p$ is equivalent to a Nim heap of size $n$. Equivalence means that adding any impartial
game by disjunctive sum gives the same win or loss for the player to move.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 2, Definition 2.2 and Theorem 2.3. Here the reachable game tree is finite,
so only natural nimbers occur. -/
noncomputable def nimber (G : ImpartialGame) (p : G.Pos) : ℕ :=
  (sprague_grundy { G with start := p }).choose

private theorem equiv_heap_iff (G : ImpartialGame) (p : G.Pos) (n : ℕ) :
    Equiv { G with start := p } (nimHeap n) ↔ n = nimber G p :=
  equiv_nimHeap_iff_eq_of_equiv_nimHeap (sprague_grundy { G with start := p }).choose_spec n

/-- **Option nimbers.** At a position $p$ of a finite impartial normal-play game $G$ (the player
without a move loses), let $S(p)$ consist of the nimbers of positions reachable from $p$ by one
move. A nimber is the size of an equivalent Nim heap. Different moves with the same nimber
contribute a single element; a terminal position gives the empty set.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 3, Definition 2.5, restricted here to finite game trees. -/
noncomputable def optionNimbers (G : ImpartialGame) (p : G.Pos) : Finset ℕ :=
  (G.moves p).image (nimber G)

/-- **Least omitted option value.** Let $p$ be any position in a finite impartial game played
under normal play (a player unable to move loses). Write $S$ for the set of nimbers after one
move from $p$, where a nimber is the size of an equivalent Nim heap. For every natural $n$,
the nimber at $p$ equals $n$ exactly when $n$ is absent from $S$ and $S$ contains each
nonnegative integer below $n$.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 2, Definition 2.2, and p. 3, Definition 2.5. This is the finite case. -/
theorem nimber_eq_iff (G : ImpartialGame) (p : G.Pos) (n : ℕ) :
    nimber G p = n ↔ n ∉ optionNimbers G p ∧ ∀ m < n, m ∈ optionNimbers G p := by
  have h := spragueGrundyValue_eq_mex_options { G with start := p } (nimber G p)
    ((equiv_heap_iff G p _).2 rfl)
  have ha : nimber G p ∉ optionNimbers G p := by
    rintro hm
    obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hm
    exact h.1 q hq ((equiv_heap_iff G q _).2 eq.symm)
  have hb (m) (hm : m < nimber G p) : m ∈ optionNimbers G p := by
    obtain ⟨q, hq, he⟩ := h.2 m hm
    exact Finset.mem_image.mpr ⟨q, hq, ((equiv_heap_iff G q m).1 he).symm⟩
  refine ⟨fun eq => eq ▸ ⟨ha, hb⟩, fun ⟨hn, hm⟩ => ?_⟩
  exact le_antisymm (le_of_not_gt fun lt => hn (hb n lt))
    (le_of_not_gt fun lt => ha (hm _ lt))

/-- **Ordinal sum.** Let $G,H$ be finite impartial games under normal play: both players have
identical moves and lose if unable to move. Their ordinal sum $G:H$ starts at the two initial
positions. From $(p,q)$ a move to an option $q'$ of $q$ keeps $p$ and yields $(p,q')$;
a move to an option $p'$ of $p$ discards the entire upper game and yields $(p',\bot)$.
Here $\bot$ is an absent upper component. From $(p,\bot)$ the only options are $(p',\bot)$
for moves $p\to p'$. Thus an absent component represents the zero game, not a reset to $H$.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 3, Definition 2.4. The finite specialization uses an explicit absence marker. -/
def ordinalSum (G H : ImpartialGame) : ImpartialGame :=
  letI := G.eqDec
  letI := H.eqDec
  { Pos := G.Pos × Option H.Pos
    eqDec := inferInstance
    start := (G.start, some H.start)
    moves := fun (a, b) =>
      let lower := (G.moves a).image (fun x => (x, none))
      match b with
      | none => lower
      | some y => lower ∪ (H.moves y).image (fun z => (a, some z))
    rank := fun (a, b) => G.rank a + b.elim 0 H.rank
    rank_lt := by
      rintro ⟨a, _ | b⟩ q h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        exact Nat.add_lt_add_right (G.rank_lt _ _ hx) 0
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
          exact lt_of_lt_of_le (G.rank_lt _ _ hx) (Nat.le_add_right _ _)
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
          exact Nat.add_lt_add_left (H.rank_lt _ _ hy) _ }

/-- **Options before the upper game is discarded.** In finite impartial normal-play games
$G,H$ (a player without a move loses), fix positions $a$ in $G$ and $b$ in $H$. A position
$r$ is one move from $(a,b)$ in the ordinal sum exactly in these two cases: $r=(x,\bot)$
for an option $x$ of $a$, or $r=(a,y)$ for an option $y$ of $b$. The symbol $\bot$ denotes
an absent upper game with no moves of its own.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 3, Definition 2.4, expressed for finite game trees. -/
theorem mem_ordinalSum_moves_iff (G H : ImpartialGame) (a : G.Pos) (b : H.Pos)
    (r : (ordinalSum G H).Pos) :
    r ∈ (ordinalSum G H).moves (a, some b) ↔
      (∃ x ∈ G.moves a, (x, none) = r) ∨ (∃ y ∈ H.moves b, (a, some y) = r) := by
  let := (ordinalSum G H).eqDec
  exact Finset.mem_union.trans (or_congr Finset.mem_image Finset.mem_image)

private theorem nimber_absent (G H : ImpartialGame) (a : G.Pos) :
    nimber (ordinalSum G H) (a, none) = nimber G a := by
  induction a using (wfRel G).induction with
  | h a ih =>
    let := G.eqDec
    let := H.eqDec
    have e : optionNimbers (ordinalSum G H) (a, none) = optionNimbers G a := by
      change ((G.moves a).image (fun x => (x, (none : Option H.Pos)))).image _ = _
      erw [Finset.image_image]
      exact Finset.image_congr (fun _ hx => ih _ hx)
    apply (nimber_eq_iff _ _ _).2
    rw [e]
    exact (nimber_eq_iff G a _).1 rfl

private theorem options_present (G H : ImpartialGame) (a : G.Pos) (b : H.Pos) :
    optionNimbers (ordinalSum G H) (a, some b) = optionNimbers G a ∪
      (H.moves b).image (fun y => nimber (ordinalSum G H) (a, some y)) := by
  let := G.eqDec
  let := H.eqDec
  let := (ordinalSum G H).eqDec
  change (((G.moves a).image (fun x => (x, (none : Option H.Pos)))) ∪
    (H.moves b).image (fun y => (a, some y))).image (nimber (ordinalSum G H)) = _
  erw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  exact Finset.image_congr (fun x _ => nimber_absent G H x)

/-- **Nimber of an ordinal sum.** Take arbitrary positions $a,b$ in finite impartial games
under normal play (a player unable to move loses). Let $\Gamma$ denote nimber, the size of an
equivalent Nim heap, and let $S(a)$ contain the nimbers reached by one move from $a$. In $a:b$
a move in $a$ removes $b$, whereas a move in $b$ keeps $a$. List the naturals outside $S(a)$ in
increasing order, starting at index $0$. The nimber of $a:b$ is the entry at index $\Gamma(b)$.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 3, unnumbered excluded-ordinal formula directly after Theorem 2.6. The paper
allows transfinite nimbers; this statement concerns the finite case. -/
theorem nimber_ordinalSum (G H : ImpartialGame) (a : G.Pos) (b : H.Pos) :
    nimber (ordinalSum G H) (a, some b) = Nat.nth (· ∉ optionNimbers G a) (nimber H b) := by
  let S := optionNimbers G a
  have hi : (Set.ofPred (· ∉ S)).Infinite := S.finite_toSet.infinite_compl
  induction b using (wfRel H).induction with
  | h b ih =>
    apply (nimber_eq_iff _ _ _).2
    rw [options_present]
    have hu := (nimber_eq_iff H b _).1 rfl
    constructor
    · intro hm
      rcases Finset.mem_union.mp hm with hl | hr
      · exact Nat.nth_mem_of_infinite hi _ hl
      · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hr
        rw [ih y hy] at he
        exact hu.1 (Finset.mem_image.mpr ⟨y, hy, Nat.nth_injective hi he⟩)
    · intro m hm
      by_cases hs : m ∈ S
      · exact Finset.mem_union_left _ hs
      · obtain ⟨k, rfl⟩ := Nat.subset_range_nth (p := (· ∉ S)) hs
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (hu.2 k ((Nat.nth_lt_nth hi).1 hm))
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨y, hy, by rw [ih y hy, he]⟩

/-- **Colon principle for the upper game.** In finite impartial games under normal play
(the player who cannot move loses), suppose positions $b,c$ have the same nimber, meaning the
same equivalent Nim heap size. For any base position $a$, the ordinal sums $a:b$ and $a:c$
have equal nimbers. A move in the base deletes the upper game; an upper move leaves the base
unchanged. Equality of the upper option sets is not assumed.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 3, Theorem 2.6(1), specialized to finite game trees. -/
theorem nimber_ordinalSum_congr_upper (G H K : ImpartialGame) (a : G.Pos) (b : H.Pos)
    (c : K.Pos) (h : nimber H b = nimber K c) :
    nimber (ordinalSum G H) (a, some b) = nimber (ordinalSum G K) (a, some c) := by
  simp only [nimber_ordinalSum, h]

/-- **Substitution in the base of an ordinal sum.** Let $a,b,c$ be positions in finite impartial
normal-play games (a player with no move loses). For a position $p$, write $S(p)$ for the set
of equivalent Nim heap sizes of its immediate options. If $S(a)=S(b)$, then
$S(a:c)=S(b:c)$. Here the colon denotes the ordinal sum: playing in the base deletes the
upper component, while playing in the upper component retains the base. The conclusion
compares whole sets of option values, not just their least omitted numbers.

Source: Gavrilović and Thumm, [arXiv:2104.13131v2](https://arxiv.org/pdf/2104.13131v2),
18 May 2021, p. 3, Theorem 2.6(2), specialized to finite game trees. -/
theorem optionNimbers_ordinalSum_congr_base (G H K : ImpartialGame) (a : G.Pos) (b : H.Pos)
    (c : K.Pos) (h : optionNimbers G a = optionNimbers H b) :
    optionNimbers (ordinalSum G K) (a, some c) = optionNimbers (ordinalSum H K) (b, some c) := by
  simp only [options_present, nimber_ordinalSum, h]

end MetaMathlibExt.SpragueGrundy
