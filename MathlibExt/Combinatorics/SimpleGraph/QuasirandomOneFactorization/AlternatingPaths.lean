/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.QuasirandomOneFactorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Alternating paths: Step 2 of Shan's proof

Step 2 of the proof of Theorem 3.3 of S. Shan, *Chromatic index of dense quasirandom graphs*,
J. Combin. Theory Ser. B 157 (2022), 429–450, for graphs.

The vertex set is split into $A$ and its complement $B$. We start from edge-disjoint matchings
$(f_i)_{i \in \iota}$ (partner maps) that use only edges inside $A$ or inside $B$, cover every
such edge, and leave equally many vertices of $A$ and of $B$ unmatched in each colour. While some
colour $i$ leaves $a \in A$ and $b \in B$ unmatched, we exchange a path $a\,b_1\,b_2\,a_2\,a_1\,b$
whose edges $a b_1$, $b_2 a_2$, $a_1 b$ cross between the sides and are in no matching, and whose
edges $b_1 b_2$, $a_2 a_1$ have colour $i$: the three cross edges get colour $i$ and the two inner
edges become uncoloured. In the end every colour class is a perfect matching.

Three counts are tracked at every vertex $v$: `freeDeg` (uncoloured edges at $v$ inside its side),
`crossColDeg` (coloured edges at $v$ across the sides) and `missDeg` (colours missing at $v$). The
uncoloured inner degree stays below a cap $T$, which makes the inner colour-$i$ edges at most
vertices "good"; at every step the path exists because the graph has many edges between any two
large sets on opposite sides (this hypothesis comes from lower regularity).

Shan's count of the vertices of $B$ that are not on a good colour-$i$ edge omits those whose
colour-$i$ edge has become a cross edge in an earlier exchange; here they are counted (at most
$\frac32$ times the number of vertices missing colour $i$ at the start).

## Main definitions

* `freeDeg`, `crossColDeg`, `missDeg`, `crossCount`: the counts above.

## Main results

* `exists_perfect_matchings_of_alternating_paths`: Step 2.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.QuasirandomOneFactorization

open Finset

variable {V : Type*} {ι : Type*}

section Counts

variable [Fintype V] [DecidableEq V] [Fintype ι] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- **Uncoloured inner degree.** Let $G$ be a simple graph on a finite vertex set $V$, let
$A \subseteq V$, and let $(f_i)_{i \in \iota}$ be a family of maps $f_i : V \to V$ indexed by a
finite set $\iota$ (the colour classes, given by partner maps). The uncoloured inner degree of a
vertex $v$ is the number of neighbours $w$ of $v$ in $G$ on the same side of $A$ as $v$ ($v \in A$
if and only if $w \in A$) such that $f_i(v) \ne w$ for every $i \in \iota$. -/
def freeDeg (f : ι → V → V) (v : V) : ℕ :=
  (univ.filter fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A) ∧ ∀ i, f i v ≠ w).card

/-- **Coloured cross degree.** Let $G$ be a simple graph on a finite vertex set $V$, let
$A \subseteq V$, and let $(f_i)_{i \in \iota}$ be a family of maps $f_i : V \to V$ indexed by a
finite set $\iota$. The coloured cross degree of a vertex $v$ is the number of neighbours $w$ of
$v$ in $G$ on the other side of $A$ (exactly one of $v$ and $w$ lies in $A$) such that
$f_i(v) = w$ for some $i \in \iota$. -/
def crossColDeg (f : ι → V → V) (v : V) : ℕ :=
  (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ i, f i v = w).card

end Counts

/-- **Missing colours.** Let $(f_i)_{i \in \iota}$ be a family of maps $f_i : V \to V$ indexed by
a finite set $\iota$. The number of colours missing at a vertex $v$ is the number of indices
$i \in \iota$ with $f_i(v) = v$. -/
def missDeg [Fintype ι] [DecidableEq V] (f : ι → V → V) (v : V) : ℕ :=
  (univ.filter fun i => f i v = v).card

-- **Leaving vertices.** The number of $w \in O$ with $g(w) \notin O$.
def crossCount [DecidableEq V] (g : V → V) (O : Finset V) : ℕ :=
  (O.filter fun w => g w ∉ O).card

section Local

variable [Fintype V] [DecidableEq V] [Fintype ι] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

private theorem freeDeg_eq_of_forall {f f' : ι → V → V} {v : V} (h : ∀ j, f' j v = f j v) :
    freeDeg G A f' v = freeDeg G A f v := by
  unfold freeDeg
  simp only [h]

private theorem crossColDeg_eq_of_forall {f f' : ι → V → V} {v : V} (h : ∀ j, f' j v = f j v) :
    crossColDeg G A f' v = crossColDeg G A f v := by
  unfold crossColDeg
  simp only [h]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem missDeg_eq_of_forall {f f' : ι → V → V} {v : V} (h : ∀ j, f' j v = f j v) :
    missDeg f' v = missDeg f v := by
  unfold missDeg
  simp only [h]

private theorem freeDeg_succ {f f' : ι → V → V} {i : ι} {v x x' : V}
    (hothers : ∀ j, j ≠ i → f' j v = f j v) (hx : f i v = x) (hadj : G.Adj v x)
    (hsame : (v ∈ A ↔ x ∈ A)) (hx' : f' i v = x') (hcross : ¬ (v ∈ A ↔ x' ∈ A))
    (hdisj : ∀ j, j ≠ i → f j v ≠ x) :
    freeDeg G A f' v = freeDeg G A f v + 1 := by
  unfold freeDeg
  have hnot : x ∉ univ.filter (fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A) ∧ ∀ j, f j v ≠ w) := by
    simp only [mem_filter, mem_univ, true_and, not_and]
    intro _ _ h
    exact h i hx
  have heq : univ.filter (fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A) ∧ ∀ j, f' j v ≠ w) =
      insert x (univ.filter (fun w => G.Adj v w ∧ (v ∈ A ↔ w ∈ A) ∧ ∀ j, f j v ≠ w)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hw : w = x
      · exact Or.inl hw
      · refine Or.inr ⟨h1, h2, fun j => ?_⟩
        by_cases hj : j = i
        · rw [hj, hx]
          exact Ne.symm hw
        · rw [← hothers j hj]
          exact h3 j
    · rintro (hw | ⟨h1, h2, h3⟩)
      · rw [hw]
        refine ⟨hadj, hsame, fun j => ?_⟩
        by_cases hj : j = i
        · rw [hj, hx']
          intro h
          rw [h] at hcross
          exact hcross hsame
        · rw [hothers j hj]
          exact hdisj j hj
      · refine ⟨h1, h2, fun j => ?_⟩
        by_cases hj : j = i
        · rw [hj, hx']
          intro h
          rw [h] at hcross
          exact hcross h2
        · rw [hothers j hj]
          exact h3 j
  rw [heq, card_insert_of_notMem hnot]

private theorem freeDeg_eq_of_fixed {f f' : ι → V → V} {i : ι} {v x' : V}
    (hothers : ∀ j, j ≠ i → f' j v = f j v) (hx : f i v = v) (hx' : f' i v = x')
    (hcross : ¬ (v ∈ A ↔ x' ∈ A)) :
    freeDeg G A f' v = freeDeg G A f v := by
  unfold freeDeg
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j => ?_⟩
    by_cases hj : j = i
    · rw [hj, hx]
      exact G.ne_of_adj h1
    · rw [← hothers j hj]
      exact h3 j
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j => ?_⟩
    by_cases hj : j = i
    · rw [hj, hx']
      intro h
      rw [h] at hcross
      exact hcross h2
    · rw [hothers j hj]
      exact h3 j

private theorem crossColDeg_succ {f f' : ι → V → V} {i : ι} {v x x' : V}
    (hothers : ∀ j, j ≠ i → f' j v = f j v) (hx : f i v = x) (hsame : (v ∈ A ↔ x ∈ A))
    (hx' : f' i v = x') (hadj' : G.Adj v x') (hcross : ¬ (v ∈ A ↔ x' ∈ A))
    (hfree : ∀ j, f j v ≠ x') :
    crossColDeg G A f' v = crossColDeg G A f v + 1 := by
  unfold crossColDeg
  have hnot : x' ∉ univ.filter (fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ j, f j v = w) := by
    simp only [mem_filter, mem_univ, true_and, not_and, not_exists]
    intro _ _ j
    exact hfree j
  have heq : univ.filter (fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ j, f' j v = w) =
      insert x' (univ.filter (fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A) ∧ ∃ j, f j v = w)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨h1, h2, j, hj⟩
      by_cases hji : j = i
      · rw [hji, hx'] at hj
        exact Or.inl hj.symm
      · exact Or.inr ⟨h1, h2, j, by rw [← hothers j hji]; exact hj⟩
    · rintro (hw | ⟨h1, h2, j, hj⟩)
      · rw [hw]
        exact ⟨hadj', hcross, i, hx'⟩
      · refine ⟨h1, h2, j, ?_⟩
        by_cases hji : j = i
        · exfalso
          rw [hji, hx] at hj
          rw [← hj] at h2
          exact h2 hsame
        · rw [hothers j hji]
          exact hj
  rw [heq, card_insert_of_notMem hnot]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem missDeg_of_fixed {f f' : ι → V → V} {i : ι} {v : V}
    (hothers : ∀ j, j ≠ i → f' j v = f j v) (hx : f i v = v) (hx' : f' i v ≠ v) :
    missDeg f' v + 1 = missDeg f v := by
  classical
  unfold missDeg
  have hnot : i ∉ univ.filter (fun j => f' j v = v) := by
    simp only [mem_filter, mem_univ, true_and]
    exact hx'
  have heq : univ.filter (fun j => f j v = v) = insert i (univ.filter fun j => f' j v = v) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases hj : j = i
      · exact Or.inl hj
      · exact Or.inr (by rw [hothers j hj]; exact h)
    · rintro (hj | h)
      · rw [hj]
        exact hx
      · by_cases hj : j = i
        · rw [hj] at h
          exact absurd h hx'
        · rw [← hothers j hj]
          exact h
  rw [heq, card_insert_of_notMem hnot]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem missDeg_of_matched {f f' : ι → V → V} {i : ι} {v : V}
    (hothers : ∀ j, j ≠ i → f' j v = f j v) (hx : f i v ≠ v) (hx' : f' i v ≠ v) :
    missDeg f' v = missDeg f v := by
  classical
  unfold missDeg
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  by_cases hj : j = i
  · rw [hj]
    exact ⟨fun h => absurd h hx', fun h => absurd h hx⟩
  · rw [hothers j hj]

end Local

section Swap

variable {G : _root_.SimpleGraph V} {A : Finset V}

/-- The hypotheses of one exchange of the path $a\,b_1\,b_2\,a_2\,a_1\,b$ in colour $i$, which
turns the family $f$ into $f'$. -/
private structure SwapHyp (G : _root_.SimpleGraph V) (A : Finset V) (f f' : ι → V → V) (i : ι)
    (a b a1 a2 b1 b2 : V) : Prop where
  mat : ∀ j, IsMatchingMap G (f j)
  disj : PairwiseEdgeDisjoint f
  ha : a ∈ A
  ha1 : a1 ∈ A
  ha2 : a2 ∈ A
  hb : b ∉ A
  hb1 : b1 ∉ A
  hb2 : b2 ∉ A
  fa : f i a = a
  fb : f i b = b
  fa1 : f i a1 = a2
  fb1 : f i b1 = b2
  a12 : a1 ≠ a2
  b12 : b1 ≠ b2
  adj1 : G.Adj a b1
  adj2 : G.Adj a2 b2
  adj3 : G.Adj a1 b
  u1 : ∀ j, f j a ≠ b1
  u2 : ∀ j, f j a2 ≠ b2
  u3 : ∀ j, f j b ≠ a1
  ea : f' i a = b1
  eb1 : f' i b1 = a
  eb2 : f' i b2 = a2
  ea2 : f' i a2 = b2
  ea1 : f' i a1 = b
  eb : f' i b = a1
  eo : ∀ v, v ≠ a → v ≠ b1 → v ≠ b2 → v ≠ a2 → v ≠ a1 → v ≠ b → f' i v = f i v
  ej : ∀ j, j ≠ i → f' j = f j

variable {f f' : ι → V → V} {i : ι} {a b a1 a2 b1 b2 : V}

private theorem ne_of_mem_of_notMem' {x y : V} (hx : x ∈ A) (hy : y ∉ A) : x ≠ y :=
  fun e => hy (e ▸ hx)

private theorem SwapHyp.fa2 (h : SwapHyp G A f f' i a b a1 a2 b1 b2) : f i a2 = a1 :=
  (h.mat i).eq_comm.mp h.fa1

private theorem SwapHyp.fb2 (h : SwapHyp G A f f' i a b a1 a2 b1 b2) : f i b2 = b1 :=
  (h.mat i).eq_comm.mp h.fb1

private theorem SwapHyp.distinct (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    a ≠ a1 ∧ a ≠ a2 ∧ b ≠ b1 ∧ b ≠ b2 ∧ a ≠ b ∧ a ≠ b1 ∧ a ≠ b2 ∧ a1 ≠ b ∧ a1 ≠ b1 ∧
      a1 ≠ b2 ∧ a2 ≠ b ∧ a2 ≠ b1 ∧ a2 ≠ b2 := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, ne_of_mem_of_notMem' h.ha h.hb,
    ne_of_mem_of_notMem' h.ha h.hb1, ne_of_mem_of_notMem' h.ha h.hb2,
    ne_of_mem_of_notMem' h.ha1 h.hb, ne_of_mem_of_notMem' h.ha1 h.hb1,
    ne_of_mem_of_notMem' h.ha1 h.hb2, ne_of_mem_of_notMem' h.ha2 h.hb,
    ne_of_mem_of_notMem' h.ha2 h.hb1, ne_of_mem_of_notMem' h.ha2 h.hb2⟩
  · have h1 := h.fa1
    rw [← e, h.fa] at h1
    exact h.a12 (e.symm.trans h1)
  · have h1 := h.fa2
    rw [← e, h.fa] at h1
    exact h.a12 (h1.symm.trans e)
  · have h1 := h.fb1
    rw [← e, h.fb] at h1
    exact h.b12 (e.symm.trans h1)
  · have h1 := h.fb2
    rw [← e, h.fb] at h1
    exact h.b12 (h1.symm.trans e)

/-- At a vertex of the path, no colour class of $f$ uses the new colour-$i$ edge. -/
private theorem SwapHyp.free (h : SwapHyp G A f f' i a b a1 a2 b1 b2) (j : ι) {v : V}
    (hv : v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2) : f j v ≠ f' i v := by
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h.ea]
    exact h.u1 j
  · rw [h.eb]
    exact h.u3 j
  · rw [h.ea1]
    intro e
    exact h.u3 j ((h.mat j).eq_comm.mp e)
  · rw [h.ea2]
    exact h.u2 j
  · rw [h.eb1]
    intro e
    exact h.u1 j ((h.mat j).eq_comm.mp e)
  · rw [h.eb2]
    intro e
    exact h.u2 j ((h.mat j).eq_comm.mp e)

private theorem SwapHyp.others (h : SwapHyp G A f f' i a b a1 a2 b1 b2) (v : V) :
    ∀ j, j ≠ i → f' j v = f j v := fun j hj => by rw [h.ej j hj]

private theorem SwapHyp.eq_of_not (h : SwapHyp G A f f' i a b a1 a2 b1 b2) {v : V}
    (hv : ¬ (v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2)) : ∀ j, f' j v = f j v := by
  intro j
  by_cases hj : j = i
  · rw [hj]
    exact h.eo v (fun e => hv (Or.inl e)) (fun e => hv (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl e)))))) (fun e => hv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
      (fun e => hv (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      (fun e => hv (Or.inr (Or.inr (Or.inl e)))) (fun e => hv (Or.inr (Or.inl e)))
  · exact h.others v j hj

private theorem SwapHyp.isMatchingMap (h : SwapHyp G A f f' i a b a1 a2 b1 b2) (j : ι) :
    IsMatchingMap G (f' j) := by
  by_cases hj : j = i
  · rw [hj]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h.distinct
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · by_cases hs : v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2
      · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [h.ea, h.eb1]
        · rw [h.eb, h.ea1]
        · rw [h.ea1, h.eb]
        · rw [h.ea2, h.eb2]
        · rw [h.eb1, h.ea]
        · rw [h.eb2, h.ea2]
      · rw [h.eq_of_not hs i]
        have hfv : ¬ (f i v = a ∨ f i v = b ∨ f i v = a1 ∨ f i v = a2 ∨ f i v = b1 ∨
            f i v = b2) := by
          intro hc
          apply hs
          rcases hc with e | e | e | e | e | e
          · exact Or.inl (by rw [← (h.mat i).eq_comm.mp e, h.fa])
          · exact Or.inr (Or.inl (by rw [← (h.mat i).eq_comm.mp e, h.fb]))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← (h.mat i).eq_comm.mp e, h.fa1]))))
          · exact Or.inr (Or.inr (Or.inl (by rw [← (h.mat i).eq_comm.mp e, h.fa2])))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (by rw [← (h.mat i).eq_comm.mp e, h.fb1])))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              (by rw [← (h.mat i).eq_comm.mp e, h.fb2])))))
        rw [h.eq_of_not hfv i, (h.mat i).invol]
    · by_cases hs : v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2
      · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [h.ea]
          exact h.adj1
        · rw [h.eb]
          exact h.adj3.symm
        · rw [h.ea1]
          exact h.adj3
        · rw [h.ea2]
          exact h.adj2
        · rw [h.eb1]
          exact h.adj1.symm
        · rw [h.eb2]
          exact h.adj2.symm
      · rw [h.eq_of_not hs i] at hv ⊢
        exact (h.mat i).adj v hv
  · rw [h.ej j hj]
    exact h.mat j

private theorem SwapHyp.pairwiseEdgeDisjoint (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    PairwiseEdgeDisjoint f' := by
  intro j j' hjj' v hv
  by_cases hs : v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2
  · by_cases hj : j = i
    · rw [hj] at hjj' ⊢
      rw [h.ej j' (Ne.symm hjj')]
      exact (h.free j' hs).symm
    · by_cases hj' : j' = i
      · rw [hj', h.ej j hj]
        exact h.free j hs
      · rw [h.ej j hj] at hv
        rw [h.ej j hj, h.ej j' hj']
        exact h.disj j j' hjj' v hv
  · rw [h.eq_of_not hs j] at hv
    rw [h.eq_of_not hs j, h.eq_of_not hs j']
    exact h.disj j j' hjj' v hv

private theorem SwapHyp.freeDeg_eq [Fintype V] [DecidableEq V] [Fintype ι] [DecidableRel G.Adj]
    (h : SwapHyp G A f f' i a b a1 a2 b1 b2) (v : V) :
    freeDeg G A f' v = freeDeg G A f v +
      (if v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2 then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  have hdis : ∀ {x y : V}, f i x = y → x ≠ y → ∀ j, j ≠ i → f j x ≠ y := by
    intro x y hxy hne j hj
    have := h.disj i j (Ne.symm hj) x (by rw [hxy]; exact Ne.symm hne)
    rw [hxy] at this
    exact Ne.symm this
  have hadjof : ∀ {x y : V}, f i x = y → x ≠ y → G.Adj x y := by
    intro x y hxy hne
    have := (h.mat i).adj x (by rw [hxy]; exact Ne.symm hne)
    rwa [hxy] at this
  by_cases hva : v = a
  · have hc : ¬ (a = a1 ∨ a = a2 ∨ a = b1 ∨ a = b2) := by tauto
    rw [hva, ite_eq_right hc, add_zero]
    exact freeDeg_eq_of_fixed (h.others a) h.fa h.ea (by simp [h.ha, h.hb1])
  by_cases hvb : v = b
  · have hc : ¬ (b = a1 ∨ b = a2 ∨ b = b1 ∨ b = b2) := by tauto
    rw [hvb, ite_eq_right hc, add_zero]
    exact freeDeg_eq_of_fixed (h.others b) h.fb h.eb (by simp [h.hb, h.ha1])
  by_cases hva1 : v = a1
  · rw [hva1, ite_eq_left (Or.inl rfl)]
    exact freeDeg_succ (h.others a1) h.fa1 (hadjof h.fa1 h14) (by simp [h.ha1, h.ha2]) h.ea1
      (by simp [h.ha1, h.hb]) (hdis h.fa1 h14)
  by_cases hva2 : v = a2
  · rw [hva2, ite_eq_left (Or.inr (Or.inl rfl))]
    exact freeDeg_succ (h.others a2) h.fa2 (hadjof h.fa2 h14') (by simp [h.ha1, h.ha2]) h.ea2
      (by simp [h.ha2, h.hb2]) (hdis h.fa2 h14')
  by_cases hvb1 : v = b1
  · rw [hvb1, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]
    exact freeDeg_succ (h.others b1) h.fb1 (hadjof h.fb1 h15) (by simp [h.hb1, h.hb2]) h.eb1
      (by simp [h.hb1, h.ha]) (hdis h.fb1 h15)
  by_cases hvb2 : v = b2
  · rw [hvb2, ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]
    exact freeDeg_succ (h.others b2) h.fb2 (hadjof h.fb2 h15') (by simp [h.hb1, h.hb2]) h.eb2
      (by simp [h.hb2, h.ha2]) (hdis h.fb2 h15')
  have hc : ¬ (v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2) := by tauto
  rw [ite_eq_right hc, add_zero]
  exact freeDeg_eq_of_forall (h.eq_of_not (by tauto))

private theorem SwapHyp.crossColDeg_eq [Fintype V] [DecidableEq V] [Fintype ι]
    [DecidableRel G.Adj] (h : SwapHyp G A f f' i a b a1 a2 b1 b2) (v : V) :
    crossColDeg G A f' v = crossColDeg G A f v +
      (if v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2 then 1 else 0) := by
  by_cases hs : v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2
  · rw [ite_eq_left hs]
    rcases hs with hv | hv | hv | hv | hv | hv <;> rw [hv]
    · exact crossColDeg_succ (h.others _) h.fa Iff.rfl h.ea h.adj1 (by simp [h.ha, h.hb1]) h.u1
    · exact crossColDeg_succ (h.others _) h.fb Iff.rfl h.eb h.adj3.symm
        (by simp [h.hb, h.ha1]) h.u3
    · exact crossColDeg_succ (h.others _) h.fa1 (by simp [h.ha1, h.ha2]) h.ea1 h.adj3
        (by simp [h.ha1, h.hb]) (fun j e => h.u3 j ((h.mat j).eq_comm.mp e))
    · exact crossColDeg_succ (h.others _) h.fa2 (by simp [h.ha1, h.ha2]) h.ea2 h.adj2
        (by simp [h.ha2, h.hb2]) h.u2
    · exact crossColDeg_succ (h.others _) h.fb1 (by simp [h.hb1, h.hb2]) h.eb1 h.adj1.symm
        (by simp [h.hb1, h.ha]) (fun j e => h.u1 j ((h.mat j).eq_comm.mp e))
    · exact crossColDeg_succ (h.others _) h.fb2 (by simp [h.hb1, h.hb2]) h.eb2 h.adj2.symm
        (by simp [h.hb2, h.ha2]) (fun j e => h.u2 j ((h.mat j).eq_comm.mp e))
  · rw [ite_eq_right hs, add_zero]
    exact crossColDeg_eq_of_forall (h.eq_of_not hs)

private theorem SwapHyp.missDeg_eq [DecidableEq V] [Fintype ι]
    (h : SwapHyp G A f f' i a b a1 a2 b1 b2) (v : V) :
    missDeg f' v + (if v = a ∨ v = b then 1 else 0) = missDeg f v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  by_cases hva : v = a
  · rw [hva, ite_eq_left (Or.inl rfl)]
    exact missDeg_of_fixed (h.others a) h.fa (by rw [h.ea]; exact h6')
  by_cases hvb : v = b
  · rw [hvb, ite_eq_left (Or.inr rfl)]
    exact missDeg_of_fixed (h.others b) h.fb (by rw [h.eb]; exact h8)
  have hc : ¬ (v = a ∨ v = b) := by tauto
  rw [ite_eq_right hc, add_zero]
  by_cases hva1 : v = a1
  · rw [hva1]
    exact missDeg_of_matched (h.others _) (by rw [h.fa1]; exact h14') (by rw [h.ea1]; exact h8')
  by_cases hva2 : v = a2
  · rw [hva2]
    exact missDeg_of_matched (h.others _) (by rw [h.fa2]; exact h14) (by rw [h.ea2]; exact h13')
  by_cases hvb1 : v = b1
  · rw [hvb1]
    exact missDeg_of_matched (h.others _) (by rw [h.fb1]; exact h15') (by rw [h.eb1]; exact h6)
  by_cases hvb2 : v = b2
  · rw [hvb2]
    exact missDeg_of_matched (h.others _) (by rw [h.fb2]; exact h15) (by rw [h.eb2]; exact h13)
  exact missDeg_eq_of_forall (h.eq_of_not (by tauto))

private theorem SwapHyp.crossCount_inside [DecidableEq V] (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    crossCount (f' i) A = crossCount (f i) A + 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  unfold crossCount
  have heq : A.filter (fun w => f' i w ∉ A) =
      insert a (insert a1 (insert a2 (A.filter fun w => f i w ∉ A))) := by
    ext w
    simp only [mem_filter, mem_insert]
    by_cases hs : w = a ∨ w = b ∨ w = a1 ∨ w = a2 ∨ w = b1 ∨ w = b2
    · rcases hs with hw | hw | hw | hw | hw | hw <;> rw [hw]
      · simp [h.ha, h.ea, h.hb1]
      · simp [h.hb, h5', h8', h11']
      · simp [h.ha1, h.ea1, h.hb]
      · simp [h.ha2, h.ea2, h.hb2]
      · simp [h.hb1, h6', h9', h12']
      · simp [h.hb2, h7', h10', h13']
    · rw [h.eq_of_not hs i]
      have hwa : w ≠ a := fun e => hs (Or.inl e)
      have hwa1 : w ≠ a1 := fun e => hs (Or.inr (Or.inr (Or.inl e)))
      have hwa2 : w ≠ a2 := fun e => hs (Or.inr (Or.inr (Or.inr (Or.inl e))))
      simp [hwa, hwa1, hwa2]
  have ha2n : a2 ∉ A.filter fun w => f i w ∉ A := by simp [h.fa2, h.ha1]
  have ha1n : a1 ∉ insert a2 (A.filter fun w => f i w ∉ A) := by simp [h.fa1, h.ha2, h14]
  have han : a ∉ insert a1 (insert a2 (A.filter fun w => f i w ∉ A)) := by
    simp [h.fa, h.ha, h1, h2]
  rw [heq, card_insert_of_notMem han, card_insert_of_notMem ha1n, card_insert_of_notMem ha2n]

private theorem SwapHyp.crossCount_outside [Fintype V] [DecidableEq V]
    (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    crossCount (f' i) Aᶜ = crossCount (f i) Aᶜ + 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  unfold crossCount
  have heq : Aᶜ.filter (fun w => f' i w ∉ Aᶜ) =
      insert b (insert b1 (insert b2 (Aᶜ.filter fun w => f i w ∉ Aᶜ))) := by
    ext w
    simp only [mem_filter, mem_insert, mem_compl, not_not]
    by_cases hs : w = a ∨ w = b ∨ w = a1 ∨ w = a2 ∨ w = b1 ∨ w = b2
    · rcases hs with hw | hw | hw | hw | hw | hw <;> rw [hw]
      · simp [h.ha, h5, h6, h7]
      · simp [h.hb, h.eb, h.ha1]
      · simp [h.ha1, h8, h9, h10]
      · simp [h.ha2, h11, h12, h13]
      · simp [h.hb1, h.eb1, h.ha]
      · simp [h.hb2, h.eb2, h.ha2]
    · rw [h.eq_of_not hs i]
      have hwb : w ≠ b := fun e => hs (Or.inr (Or.inl e))
      have hwb1 : w ≠ b1 := fun e => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      have hwb2 : w ≠ b2 := fun e => hs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
      simp [hwb, hwb1, hwb2]
  have hb2n : b2 ∉ Aᶜ.filter fun w => f i w ∉ Aᶜ := by simp [h.fb2, h.hb1]
  have hb1n : b1 ∉ insert b2 (Aᶜ.filter fun w => f i w ∉ Aᶜ) := by simp [h.fb1, h.hb2, h15]
  have hbn : b ∉ insert b1 (insert b2 (Aᶜ.filter fun w => f i w ∉ Aᶜ)) := by
    simp [h.fb, h.hb, h3, h4]
  rw [heq, card_insert_of_notMem hbn, card_insert_of_notMem hb1n, card_insert_of_notMem hb2n]

private theorem SwapHyp.filter_fixed [DecidableEq V] (h : SwapHyp G A f f' i a b a1 a2 b1 b2)
    (S : Finset V) :
    S.filter (fun v => f i v = v) =
      (S.filter fun v => f' i v = v ∨ v = a ∨ v = b) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  ext w
  simp only [mem_filter]
  by_cases hs : w = a ∨ w = b ∨ w = a1 ∨ w = a2 ∨ w = b1 ∨ w = b2
  · rcases hs with hw | hw | hw | hw | hw | hw <;> rw [hw]
    · simp [h.fa]
    · simp [h.fb]
    · simp [h.fa1, h.ea1, h14', h1', h8, h8']
    · simp [h.fa2, h.ea2, h14, h2', h11, h13']
    · simp [h.fb1, h.eb1, h15', h3', h6, h6']
    · simp [h.fb2, h.eb2, h15, h4', h7', h13]
  · rw [h.eq_of_not hs i]
    have hwa : w ≠ a := fun e => hs (Or.inl e)
    have hwb : w ≠ b := fun e => hs (Or.inr (Or.inl e))
    simp [hwa, hwb]

private theorem SwapHyp.card_fixed [Fintype V] [DecidableEq V]
    (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    (univ.filter fun v => f' i v = v).card + 2 = (univ.filter fun v => f i v = v).card := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  have heq : univ.filter (fun v => f i v = v) =
      insert a (insert b (univ.filter fun v => f' i v = v)) := by
    rw [h.filter_fixed]
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    tauto
  have hbn : b ∉ univ.filter (fun v => f' i v = v) := by simp [h.eb, h8]
  have han : a ∉ insert b (univ.filter fun v => f' i v = v) := by simp [h.ea, h5, h6']
  rw [heq, card_insert_of_notMem han, card_insert_of_notMem hbn]

private theorem SwapHyp.card_fixed_inside [DecidableEq V] (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    (A.filter fun v => f' i v = v).card + 1 = (A.filter fun v => f i v = v).card := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  have heq : A.filter (fun v => f i v = v) = insert a (A.filter fun v => f' i v = v) := by
    rw [h.filter_fixed]
    ext w
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hw, e | e | e⟩
      · exact Or.inr ⟨hw, e⟩
      · exact Or.inl e
      · rw [e] at hw
        exact absurd hw h.hb
    · rintro (e | ⟨hw, e⟩)
      · rw [e]
        exact ⟨h.ha, Or.inr (Or.inl rfl)⟩
      · exact ⟨hw, Or.inl e⟩
  have han : a ∉ A.filter (fun v => f' i v = v) := by simp [h.ea, h6']
  rw [heq, card_insert_of_notMem han]

private theorem SwapHyp.card_fixed_outside [Fintype V] [DecidableEq V]
    (h : SwapHyp G A f f' i a b a1 a2 b1 b2) :
    (Aᶜ.filter fun v => f' i v = v).card + 1 = (Aᶜ.filter fun v => f i v = v).card := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h.distinct
  have h1' := h1.symm
  have h2' := h2.symm
  have h3' := h3.symm
  have h4' := h4.symm
  have h5' := h5.symm
  have h6' := h6.symm
  have h7' := h7.symm
  have h8' := h8.symm
  have h9' := h9.symm
  have h10' := h10.symm
  have h11' := h11.symm
  have h12' := h12.symm
  have h13' := h13.symm
  have h14 := h.a12
  have h14' := h.a12.symm
  have h15 := h.b12
  have h15' := h.b12.symm
  have heq : Aᶜ.filter (fun v => f i v = v) = insert b (Aᶜ.filter fun v => f' i v = v) := by
    rw [h.filter_fixed]
    ext w
    simp only [mem_filter, mem_insert, mem_compl]
    constructor
    · rintro ⟨hw, e | e | e⟩
      · exact Or.inr ⟨hw, e⟩
      · rw [e] at hw
        exact absurd h.ha hw
      · exact Or.inl e
    · rintro (e | ⟨hw, e⟩)
      · rw [e]
        exact ⟨h.hb, Or.inr (Or.inr rfl)⟩
      · exact ⟨hw, Or.inl e⟩
  have hbn : b ∉ Aᶜ.filter (fun v => f' i v = v) := by simp [h.eb, h8]
  rw [heq, card_insert_of_notMem hbn]

end Swap


section Iteration

variable [Fintype V] [DecidableEq V] [Fintype ι] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The invariant of Step 2. -/
private structure S2Inv (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (f : ι → V → V) (M T U0 U1 : ℕ) : Prop where
  mat : ∀ i, IsMatchingMap G (f i)
  disj : PairwiseEdgeDisjoint f
  bal : ∀ i, (A.filter fun v => f i v = v).card = (Aᶜ.filter fun v => f i v = v).card
  cu : ∀ v, crossColDeg G A f v + missDeg f v ≤ M + freeDeg G A f v
  r : ∀ v, freeDeg G A f v ≤ T
  sA : ∑ v ∈ A, freeDeg G A f v + ∑ v, missDeg f v ≤ U0
  sB : ∑ v ∈ Aᶜ, freeDeg G A f v + ∑ v, missDeg f v ≤ U0
  cA : ∀ i, 2 * crossCount (f i) A + 3 * (univ.filter fun v => f i v = v).card ≤ 3 * U1
  cB : ∀ i, 2 * crossCount (f i) Aᶜ + 3 * (univ.filter fun v => f i v = v).card ≤ 3 * U1
  sEq : ∑ v ∈ A, freeDeg G A f v = ∑ v ∈ Aᶜ, freeDeg G A f v

/-- Many vertices on the other side of $x$ are joined to $x$ by an uncoloured edge and lie on a
good inner edge of colour $i$. -/
private theorem le_card_candidates (f : ι → V → V) (hmat : ∀ j, IsMatchingMap G (f j))
    {M T U0 U1 Q L δ : ℕ} (i : ι) (x : V) (O : Finset V)
    (hO : ∀ w, w ∈ O ↔ ¬ (x ∈ A ↔ w ∈ A))
    (hcr : 2 * crossCount (f i) O + 3 * (univ.filter fun v => f i v = v).card ≤ 3 * U1)
    (hsum : ∑ v ∈ O, freeDeg G A f v ≤ U0) (hT : 0 < T) (hQ : U0 ≤ T * Q)
    (hcx : crossColDeg G A f x ≤ M + T)
    (hδx : δ ≤ (univ.filter fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A)).card)
    (hbud : M + T + 3 * U1 + 2 * Q + L ≤ δ) :
    L ≤ (O.filter fun w => G.Adj x w ∧ (∀ j, f j x ≠ w) ∧ f i w ∈ O ∧ f i w ≠ w ∧
      freeDeg G A f w < T ∧ freeDeg G A f (f i w) < T).card := by
  let N := O.filter fun w => G.Adj x w ∧ (∀ j, f j x ≠ w) ∧ f i w ∈ O ∧ f i w ≠ w ∧
      freeDeg G A f w < T ∧ freeDeg G A f (f i w) < T
  let E1 := univ.filter fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A) ∧ ∃ j, f j x = w
  let E2 := univ.filter fun w => f i w = w
  let E3 := O.filter fun w => f i w ∉ O
  let E4 := O.filter fun w => T ≤ freeDeg G A f w
  let E5 := O.filter fun w => f i w ∈ O ∧ T ≤ freeDeg G A f (f i w)
  have hE1 : E1.card ≤ M + T := hcx
  have hE23 : E2.card + E3.card ≤ 3 * U1 := by
    have : 2 * E3.card + 3 * E2.card ≤ 3 * U1 := hcr
    omega
  have hE4 : E4.card ≤ Q := by
    have h1 : T * E4.card ≤ ∑ v ∈ O, freeDeg G A f v := by
      calc T * E4.card = ∑ _v ∈ E4, T := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ E4, freeDeg G A f v := sum_le_sum fun v hv => (mem_filter.mp hv).2
        _ ≤ ∑ v ∈ O, freeDeg G A f v :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    exact Nat.le_of_mul_le_mul_left (h1.trans (hsum.trans hQ)) hT
  have hE5 : E5.card ≤ E4.card := by
    refine card_le_card_of_injOn (f i) (fun w hw => ?_) ((hmat i).injective.injOn)
    rw [mem_coe, mem_filter] at hw
    rw [mem_coe, mem_filter]
    exact ⟨hw.2.1, hw.2.2⟩
  have hcover : univ.filter (fun w => G.Adj x w ∧ ¬ (x ∈ A ↔ w ∈ A)) ⊆
      N ∪ (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ E5)))) := by
    intro w hw
    rw [mem_filter] at hw
    obtain ⟨-, hadj, hcr'⟩ := hw
    have hwO : w ∈ O := (hO w).mpr hcr'
    simp only [mem_union]
    by_cases h1 : ∃ j, f j x = w
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, hadj, hcr', h1⟩))
    push Not at h1
    by_cases h2 : f i w = w
    · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _, h2⟩)))
    by_cases h3 : f i w ∈ O
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hwO, h3⟩))))
    by_cases h4 : T ≤ freeDeg G A f w
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨hwO, h4⟩)))))
    by_cases h5 : T ≤ freeDeg G A f (f i w)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨hwO, h3, h5⟩)))))
    push Not at h4 h5
    exact Or.inl (mem_filter.mpr ⟨hwO, hadj, h1, h3, h2, h4, h5⟩)
  have hc := card_le_card hcover
  have u1 := card_union_le N (E1 ∪ (E2 ∪ (E3 ∪ (E4 ∪ E5))))
  have u2 := card_union_le E1 (E2 ∪ (E3 ∪ (E4 ∪ E5)))
  have u3 := card_union_le E2 (E3 ∪ (E4 ∪ E5))
  have u4 := card_union_le E3 (E4 ∪ E5)
  have u5 := card_union_le E4 E5
  have : L ≤ N.card := by omega
  exact this

omit [Fintype V] [DecidableEq V] in
private theorem sum_ite_eq_two_of {S : Finset V} {x y : V} (P : V → Prop) [DecidablePred P]
    (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) (hP : ∀ v ∈ S, P v ↔ (v = x ∨ v = y)) :
    ∑ v ∈ S, (if P v then 1 else 0) = 2 := by
  classical
  rw [sum_boole, Nat.cast_id]
  have : S.filter P = {x, y} := by
    ext v
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hv, hp⟩
      exact (hP v hv).mp hp
    · rintro (e | e)
      · rw [e]
        exact ⟨hx, (hP _ hx).mpr (Or.inl rfl)⟩
      · rw [e]
        exact ⟨hy, (hP _ hy).mpr (Or.inr rfl)⟩
  rw [this, card_pair hxy]

private theorem sum_ite_eq_two {x y : V} (hxy : x ≠ y) :
    ∑ v, (if v = x ∨ v = y then 1 else 0) = 2 := by
  rw [sum_boole, Nat.cast_id]
  have : (univ.filter fun v => v = x ∨ v = y) = {x, y} := by
    ext v
    simp
  rw [this, card_pair hxy]

/-- One exchange of an alternating path. -/
private theorem step {M T U0 U1 Q L δ : ℕ} (hT : 0 < T) (hQ : U0 ≤ T * Q)
    (hδ : ∀ v, δ ≤ (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card)
    (hbud : M + T + 3 * U1 + 2 * Q + L ≤ δ)
    (hdense : ∀ S S', S ⊆ A → S' ⊆ Aᶜ → L ≤ S.card → L ≤ S'.card →
      (M + T) * S.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card)
    {f : ι → V → V} (hf : S2Inv G A f M T U0 U1) {i : ι} {v0 : V} (hv0 : f i v0 = v0) :
    ∃ f' : ι → V → V, S2Inv G A f' M T U0 U1 ∧ ∑ v, missDeg f' v < ∑ v, missDeg f v := by
  classical
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ A, f i a = a := by
    by_cases h : v0 ∈ A
    · exact ⟨v0, h, hv0⟩
    · have hpos : 0 < (Aᶜ.filter fun v => f i v = v).card :=
        card_pos.mpr ⟨v0, mem_filter.mpr ⟨mem_compl.mpr h, hv0⟩⟩
      rw [← hf.bal i] at hpos
      obtain ⟨a, ha⟩ := card_pos.mp hpos
      exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  obtain ⟨b, hb, hfb⟩ : ∃ b, b ∉ A ∧ f i b = b := by
    have hpos : 0 < (A.filter fun v => f i v = v).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hfa⟩⟩
    rw [hf.bal i] at hpos
    obtain ⟨b, hb⟩ := card_pos.mp hpos
    exact ⟨b, mem_compl.mp (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hcx : ∀ x, crossColDeg G A f x ≤ M + T := fun x => by
    have := hf.cu x
    have := hf.r x
    omega
  have hsumA : ∑ v ∈ A, freeDeg G A f v ≤ U0 := by
    have := hf.sA
    omega
  have hsumB : ∑ v ∈ Aᶜ, freeDeg G A f v ≤ U0 := by
    have := hf.sB
    omega
  have hLB := le_card_candidates f hf.mat i a Aᶜ (fun w => by simp [ha]) (hf.cB i) hsumB hT hQ
    (hcx a) (hδ a) hbud
  have hLA := le_card_candidates f hf.mat i b A (fun w => by simp [hb]) (hf.cA i) hsumA hT hQ
    (hcx b) (hδ b) hbud
  set NB := Aᶜ.filter fun w => G.Adj a w ∧ (∀ j, f j a ≠ w) ∧ f i w ∈ Aᶜ ∧ f i w ≠ w ∧
      freeDeg G A f w < T ∧ freeDeg G A f (f i w) < T with hNB
  set NA := A.filter fun w => G.Adj b w ∧ (∀ j, f j b ≠ w) ∧ f i w ∈ A ∧ f i w ≠ w ∧
      freeDeg G A f w < T ∧ freeDeg G A f (f i w) < T with hNA
  have hMBc : (NB.image (f i)).card = NB.card := card_image_of_injective _ (hf.mat i).injective
  have hMAc : (NA.image (f i)).card = NA.card := card_image_of_injective _ (hf.mat i).injective
  have hMBsub : NB.image (f i) ⊆ Aᶜ := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hu).2.2.2.1
  have hMAsub : NA.image (f i) ⊆ A := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact (mem_filter.mp hu).2.2.2.1
  have hd := hdense (NA.image (f i)) (NB.image (f i)) hMAsub hMBsub (by rw [hMAc]; exact hLA)
    (by rw [hMBc]; exact hLB)
  obtain ⟨a2, ha2M, b2, hb2M, hadj2, hu2⟩ : ∃ a2 ∈ NA.image (f i), ∃ b2 ∈ NB.image (f i),
      G.Adj a2 b2 ∧ ∀ j, f j a2 ≠ b2 := by
    by_contra hcon
    push Not at hcon
    have hle : (((NA.image (f i)) ×ˢ (NB.image (f i))).filter fun q => G.Adj q.1 q.2).card ≤
        ∑ u ∈ NA.image (f i), crossColDeg G A f u := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := NA.image (f i))
        (fun q hq => (mem_product.mp (mem_filter.mp hq).1).1)]
      refine sum_le_sum fun u hu => ?_
      unfold crossColDeg
      refine card_le_card_of_injOn Prod.snd (fun q hq => ?_) (fun q hq q' hq' hqq => ?_)
      · rw [mem_coe, mem_filter, mem_filter] at hq
        rw [mem_coe, mem_filter]
        obtain ⟨⟨hqp, hqadj⟩, hq1⟩ := hq
        obtain ⟨hq1m, hq2m⟩ := mem_product.mp hqp
        have huA : u ∈ A := hMAsub hu
        have hq2 : q.2 ∉ A := mem_compl.mp (hMBsub hq2m)
        obtain ⟨j, hj⟩ := hcon q.1 hq1m q.2 hq2m hqadj
        refine ⟨mem_univ _, by rw [← hq1]; exact hqadj, by simp [huA, hq2], j, ?_⟩
        rw [← hq1]
        exact hj
      · rw [mem_coe, mem_filter] at hq hq'
        exact Prod.ext (hq.2.trans hq'.2.symm) hqq
    have hle2 : ∑ u ∈ NA.image (f i), crossColDeg G A f u ≤ (M + T) * (NA.image (f i)).card := by
      calc ∑ u ∈ NA.image (f i), crossColDeg G A f u ≤ ∑ _u ∈ NA.image (f i), (M + T) :=
            sum_le_sum fun u _ => hcx u
        _ = (M + T) * (NA.image (f i)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    exact absurd hd (not_lt.mpr (hle.trans hle2))
  obtain ⟨a1, ha1N, ha1e⟩ := mem_image.mp ha2M
  obtain ⟨b1, hb1N, hb1e⟩ := mem_image.mp hb2M
  rw [hNA, mem_filter] at ha1N
  rw [hNB, mem_filter] at hb1N
  obtain ⟨ha1, hadj3', hu3, -, ha1fix, hfa1T, hfa2T⟩ := ha1N
  obtain ⟨hb1, hadj1, hu1, -, hb1fix, hfb1T, hfb2T⟩ := hb1N
  rw [ha1e] at ha1fix hfa2T
  rw [hb1e] at hb1fix hfb2T
  have hb1' : b1 ∉ A := mem_compl.mp hb1
  have ha2 : a2 ∈ A := hMAsub ha2M
  have hb2 : b2 ∉ A := mem_compl.mp (hMBsub hb2M)
  have hx : ∀ {x y : V}, x ∈ A → y ∉ A → x ≠ y := fun hx hy e => hy (e ▸ hx)
  -- distinctness
  have na1 : a1 ≠ a2 := fun e => ha1fix e.symm
  have nb1 : b1 ≠ b2 := fun e => hb1fix e.symm
  have fa2 : f i a2 = a1 := (hf.mat i).eq_comm.mp ha1e
  have fb2 : f i b2 = b1 := (hf.mat i).eq_comm.mp hb1e
  have n1 : a ≠ a1 := fun e => na1 (by rw [← e] at ha1e; rw [hfa] at ha1e; exact e.symm.trans ha1e)
  have n2 : a ≠ a2 := fun e => na1 (by rw [← e] at fa2; rw [hfa] at fa2; exact fa2.symm.trans e)
  have n3 : b ≠ b1 := fun e => nb1 (by rw [← e] at hb1e; rw [hfb] at hb1e; exact e.symm.trans hb1e)
  have n4 : b ≠ b2 := fun e => nb1 (by rw [← e] at fb2; rw [hfb] at fb2; exact fb2.symm.trans e)
  have c1 := hx ha hb
  have c2 := hx ha hb1'
  have c3 := hx ha hb2
  have c4 := hx ha1 hb
  have c5 := hx ha1 hb1'
  have c6 := hx ha1 hb2
  have c7 := hx ha2 hb
  have c8 := hx ha2 hb1'
  have c9 := hx ha2 hb2
  let s6 : V → V := fun v =>
    if v = a then b1 else if v = b1 then a else if v = b2 then a2 else
    if v = a2 then b2 else if v = a1 then b else if v = b then a1 else f i v
  let f' : ι → V → V := fun j => if j = i then s6 else f j
  have hf'i : f' i = s6 := by simp [f']
  have hS : SwapHyp G A f f' i a b a1 a2 b1 b2 :=
    { mat := hf.mat
      disj := hf.disj
      ha := ha
      ha1 := ha1
      ha2 := ha2
      hb := hb
      hb1 := hb1'
      hb2 := hb2
      fa := hfa
      fb := hfb
      fa1 := ha1e
      fb1 := hb1e
      a12 := na1
      b12 := nb1
      adj1 := hadj1
      adj2 := hadj2
      adj3 := hadj3'.symm
      u1 := hu1
      u2 := hu2
      u3 := hu3
      ea := by rw [hf'i]; simp [s6]
      eb1 := by rw [hf'i]; simp [s6, c2.symm]
      eb2 := by rw [hf'i]; simp [s6, c3.symm, nb1.symm]
      ea2 := by rw [hf'i]; simp [s6, n2.symm, c8, c9]
      ea1 := by rw [hf'i]; simp [s6, n1.symm, c5, c6, na1]
      eb := by rw [hf'i]; simp [s6, c1.symm, n3, n4, c7.symm, c4.symm]
      eo := by
        intro v h1 h2 h3 h4 h5 h6
        rw [hf'i]
        simp [s6, h1, h2, h3, h4, h5, h6]
      ej := by
        intro j hj
        simp [f', hj] }
  have hmd : ∑ v, missDeg f' v + 2 = ∑ v, missDeg f v := by
    rw [← sum_ite_eq_two c1, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => hS.missDeg_eq v
  have hfdA : ∑ v ∈ A, freeDeg G A f' v = ∑ v ∈ A, freeDeg G A f v + 2 := by
    rw [← sum_ite_eq_two_of (S := A) (fun v => v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2) na1 ha1 ha2
      (fun v hv => ⟨fun hP => by
        rcases hP with e | e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · rw [e] at hv
          exact absurd hv hb1'
        · rw [e] at hv
          exact absurd hv hb2, fun hP => by tauto⟩), ← sum_add_distrib]
    exact sum_congr rfl fun v _ => hS.freeDeg_eq v
  have hfdB : ∑ v ∈ Aᶜ, freeDeg G A f' v = ∑ v ∈ Aᶜ, freeDeg G A f v + 2 := by
    rw [← sum_ite_eq_two_of (S := Aᶜ) (fun v => v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2) nb1
      (mem_compl.mpr hb1') (mem_compl.mpr hb2)
      (fun v hv => ⟨fun hP => by
        rw [mem_compl] at hv
        rcases hP with e | e | e | e
        · rw [e] at hv
          exact absurd ha1 hv
        · rw [e] at hv
          exact absurd ha2 hv
        · exact Or.inl e
        · exact Or.inr e, fun hP => by tauto⟩), ← sum_add_distrib]
    exact sum_congr rfl fun v _ => hS.freeDeg_eq v
  refine ⟨f', ?_, ?_⟩
  · refine ⟨hS.isMatchingMap, hS.pairwiseEdgeDisjoint, fun j => ?_, fun v => ?_, fun v => ?_,
      ?_, ?_, fun j => ?_, fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · rw [hj]
        have h1 := hS.card_fixed_inside
        have h2 := hS.card_fixed_outside
        have h3 := hf.bal i
        omega
      · rw [hS.ej j hj]
        exact hf.bal j
    · rw [hS.freeDeg_eq, hS.crossColDeg_eq]
      have h1 := hS.missDeg_eq v
      have h2 := hf.cu v
      have hI : (if v = a ∨ v = b ∨ v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2 then 1 else 0) ≤
          (if v = a ∨ v = b then 1 else 0) +
            (if v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2 then 1 else 0) := by
        split_ifs <;> first | omega | (exfalso; tauto)
      omega
    · rw [hS.freeDeg_eq]
      by_cases h4 : v = a1 ∨ v = a2 ∨ v = b1 ∨ v = b2
      · rw [ite_eq_left h4]
        rcases h4 with e | e | e | e <;> rw [e] <;> omega
      · rw [ite_eq_right h4, add_zero]
        exact hf.r v
    · have := hfdA
      have := hmd
      have := hf.sA
      omega
    · have := hfdB
      have := hmd
      have := hf.sB
      omega
    · by_cases hj : j = i
      · rw [hj]
        have h1 := hS.crossCount_inside
        have h2 := hS.card_fixed
        have h3 := hf.cA i
        omega
      · rw [hS.ej j hj]
        exact hf.cA j
    · by_cases hj : j = i
      · rw [hj]
        have h1 := hS.crossCount_outside
        have h2 := hS.card_fixed
        have h3 := hf.cB i
        omega
      · rw [hS.ej j hj]
        exact hf.cB j
    · have := hf.sEq
      omega
  · omega

/-- **Step 2 of Shan's proof: alternating paths.** Let $G$ be a simple graph on a finite vertex
set $V$, let $A \subseteq V$, write $B = V \setminus A$, and let $\iota$ be a finite set of
colours. A partner map of a matching of $G$ is a map $g : V \to V$ with $g(g(v)) = v$ for all $v$
and $v$ adjacent to $g(v)$ whenever $g(v) \ne v$; a family $(g_i)_{i \in \iota}$ of maps is
pairwise edge-disjoint when $g_i(v) \ne g_j(v)$ for all $i \ne j$ and all $v$ with
$g_i(v) \ne v$. For such a family write $m(v)$ for the number of $i$ with $g_i(v) = v$, $u(v)$
for the number of neighbours $w$ of $v$ on the same side as $v$ with $g_i(v) \ne w$ for all $i$,
and $x(v)$ for the number of neighbours $w$ of $v$ on the other side with $g_i(v) = w$ for some
$i$.

Let $(f^0_i)_{i \in \iota}$ be a pairwise edge-disjoint family of partner maps of matchings of $G$
such that $f^0_i(v) \in A$ if and only if $v \in A$, for every edge $uw$ of $G$ with both ends in
$A$ or both in $B$ there is an $i$ with $f^0_i(u) = w$, and for every $i$ the maps $f^0_i$ fix
equally many vertices of $A$ and of $B$. Let $M, T, U_0, U_1, Q, L, \delta$ be natural numbers
such that, for $f^0$, $m(v) \le M$ for every $v$, $\sum_{v \in V} m(v) \le U_0$, and every
$f^0_i$ has at most $U_1$ fixed points; further $0 < T$, $U_0 \le TQ$, every vertex has at least
$\delta$ neighbours on the other side, $M + T + 3U_1 + 2Q + L \le \delta$, and for all
$S \subseteq A$ and $S' \subseteq B$ with $|S| \ge L$ and $|S'| \ge L$ more than $(M + T)|S|$
pairs $(s, s') \in S \times S'$ have $s$ adjacent to $s'$.

Then there is a pairwise edge-disjoint family $(f_i)_{i \in \iota}$ of partner maps of matchings
of $G$ without fixed points (perfect matchings) such that, for this family, $u(v) \le T$ and
$x(v) \le M + T$ for every $v$, and
$\sum_{v \in A} u(v) = \sum_{v \in B} u(v) \le U_0$.

Source: S. Shan, *Chromatic index of dense quasirandom graphs*, J. Combin. Theory Ser. B 157
(2022), 429–450, proof of Theorem 3.3 (Step 2), for graphs.
-/
theorem exists_perfect_matchings_of_alternating_paths {f₀ : ι → V → V}
    (h0m : ∀ i, IsMatchingMap G (f₀ i)) (h0d : PairwiseEdgeDisjoint f₀)
    (h0in : ∀ i v, (f₀ i v ∈ A ↔ v ∈ A))
    (h0cov : ∀ u w, G.Adj u w → (u ∈ A ↔ w ∈ A) → ∃ i, f₀ i u = w)
    (h0bal : ∀ i, (A.filter fun v => f₀ i v = v).card = (Aᶜ.filter fun v => f₀ i v = v).card)
    {M T U0 U1 Q L δ : ℕ} (hM : ∀ v, missDeg f₀ v ≤ M) (hU0 : ∑ v, missDeg f₀ v ≤ U0)
    (hU1 : ∀ i, (univ.filter fun v => f₀ i v = v).card ≤ U1) (hT : 0 < T) (hQ : U0 ≤ T * Q)
    (hδ : ∀ v, δ ≤ (univ.filter fun w => G.Adj v w ∧ ¬ (v ∈ A ↔ w ∈ A)).card)
    (hbud : M + T + 3 * U1 + 2 * Q + L ≤ δ)
    (hdense : ∀ S S', S ⊆ A → S' ⊆ Aᶜ → L ≤ S.card → L ≤ S'.card →
      (M + T) * S.card < ((S ×ˢ S').filter fun q => G.Adj q.1 q.2).card) :
    ∃ f : ι → V → V, (∀ i, IsMatchingMap G (f i)) ∧ (∀ i v, f i v ≠ v) ∧
      PairwiseEdgeDisjoint f ∧ (∀ v, freeDeg G A f v ≤ T) ∧
      (∀ v, crossColDeg G A f v ≤ M + T) ∧
      ∑ v ∈ A, freeDeg G A f v ≤ U0 ∧ ∑ v ∈ Aᶜ, freeDeg G A f v ≤ U0 ∧
      ∑ v ∈ A, freeDeg G A f v = ∑ v ∈ Aᶜ, freeDeg G A f v := by
  have hfd0 : ∀ v, freeDeg G A f₀ v = 0 := by
    intro v
    unfold freeDeg
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨h1, h2, h3⟩
    obtain ⟨i, hi⟩ := h0cov v w h1 h2
    exact h3 i hi
  have hcd0 : ∀ v, crossColDeg G A f₀ v = 0 := by
    intro v
    unfold crossColDeg
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨-, h2, i, hi⟩
    exact h2 (by rw [← hi]; exact (h0in i v).symm)
  have hcc : ∀ i (O : Finset V), (O = A ∨ O = Aᶜ) → crossCount (f₀ i) O = 0 := by
    intro i O hO
    unfold crossCount
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hfw
    rcases hO with rfl | rfl
    · exact hfw ((h0in i w).mpr hw)
    · rw [mem_compl] at hw hfw
      exact hfw (fun h => hw ((h0in i w).mp h))
  have hinv : S2Inv G A f₀ M T U0 U1 :=
    { mat := h0m
      disj := h0d
      bal := h0bal
      cu := fun v => by rw [hfd0, hcd0]; have := hM v; omega
      r := fun v => by rw [hfd0]; exact Nat.zero_le _
      sA := by rw [sum_eq_zero fun v _ => hfd0 v]; omega
      sB := by rw [sum_eq_zero fun v _ => hfd0 v]; omega
      cA := fun i => by rw [hcc i A (Or.inl rfl)]; have := hU1 i; omega
      cB := fun i => by rw [hcc i Aᶜ (Or.inr rfl)]; have := hU1 i; omega
      sEq := by rw [sum_eq_zero fun v _ => hfd0 v, sum_eq_zero fun v _ => hfd0 v] }
  have key : ∀ n, ∀ f : ι → V → V, S2Inv G A f M T U0 U1 → ∑ v, missDeg f v = n →
      ∃ f' : ι → V → V, S2Inv G A f' M T U0 U1 ∧ ∀ i v, f' i v ≠ v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hf hn
      by_cases hall : ∀ i v, f i v ≠ v
      · exact ⟨f, hf, hall⟩
      push Not at hall
      obtain ⟨i, v0, hv0⟩ := hall
      obtain ⟨f', hf', hlt⟩ := step hT hQ hδ hbud hdense hf hv0
      exact ih _ (hn ▸ hlt) f' hf' rfl
  obtain ⟨f, hf, hperf⟩ := key _ f₀ hinv rfl
  refine ⟨f, hf.mat, hperf, hf.disj, hf.r, fun v => ?_, ?_, ?_, hf.sEq⟩
  · have := hf.cu v
    have := hf.r v
    omega
  · have := hf.sA
    omega
  · have := hf.sB
    omega

end Iteration

end MathlibExt.Combinatorics.QuasirandomOneFactorization
