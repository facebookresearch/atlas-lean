/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # What remains of an ordered binary parse when every observed triple needs an anchor -/

@[expose] public section
namespace AnchorClade

/-- **A parse shape is a terminal or an ordered pair of child shapes.**
The terminals are named by their distinct consecutive positions in the leaf
order. Both children of a fork are present. No extra name labels a fork.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary parses. The shape register is local. Defined here. -/
inductive Tree where
  | tip
  | fork (left right : Tree)
  deriving DecidableEq

/-- **The width counts the terminals in a shape.**
Each terminal has width one and the two children's widths add at a fork.
A subtree beginning at position $o$ occupies the next width-many positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies parse leaves. The width register is local. Defined here. -/
def width : Tree → ℕ
  | .tip => 1
  | .fork l r => width l+width r

private theorem positive (t : Tree) : 0<width t := by induction t <;> simp [width, *]

/-- **The rooted triple reports whether its two leftmost names stay together.**
The shape starts at position $o$. For three leaf positions $i<j<k$ in its
range, the answer is true when the first two have a common ancestor strictly
below their common ancestor with the third. False means the last two stay
together. Only valid increasing triples are interpreted as observations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The ordered three-leaf observation is local. Defined here. -/
def leftPair (o i j k : ℕ) : Tree → Bool
  | .tip => false
  | .fork l r => if k<o+width l then leftPair o i j k l else
      if o+width l ≤ i then leftPair (o+width l) i j k r else decide (j<o+width l)

/-- **Only triples including an anchor are compared on two equally wide parses.**
The leaves begin at $o$ in both shapes. Every increasing triple of distinct
positions containing at least one name selected by $A$ must give the same
closest-pair answer. The equal-width requirement is part of the observation;
the set of anchors may be empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered leaf lists. The anchored survey is local. Defined here. -/
def survey (A : ℕ → Prop) (o : ℕ) (t u : Tree) : Prop :=
  width t=width u ∧ ∀ i j k,o ≤ i → i<j → j<k → k<o+width t → (A i ∨ A j ∨ A k) →
    leftPair o i j k t=leftPair o i j k u

/-- **A blind subtree can change its entire association while retaining its ordered width.**
At the given starting position, any unanchored block can be replaced by any
shape of equal width. Outside such blocks a terminal stays a terminal, and
at a fork both children must agree under these same rules at their proper
starting positions. The left child's width is the same on the two sides.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered subtree substitution. The blind-block equivalence is local. Defined here. -/
inductive Outside (A : ℕ → Prop) : ℕ → Tree → Tree → Prop where
  | blind {o t u} (sz : width t=width u) (empty : ∀ i,o ≤ i → i<o+width t → ¬A i) : Outside A o t u
  | tip (o) : Outside A o .tip .tip
  | fork {o l r L R} (sz : width l=width L) (left : Outside A o l L)
      (right : Outside A (o+width l) r R) : Outside A o (.fork l r) (.fork L R)

private theorem forward {A o t u} (h : Outside A o t u) : survey A o t u := by
  induction h with
  | blind sz empty =>
    refine ⟨sz,?_⟩; intro i j k oi ij jk last mark
    rcases mark with a|a|a <;> exact False.elim (empty _ (by omega) (by omega) a)
  | tip => exact ⟨rfl,fun _ _ _ _ _ _ _ _ => rfl⟩
  | @fork o l r L R sz _ _ a b =>
    refine ⟨by simp [width,sz,b.1],?_⟩; intro i j k oi ij jk stop mark
    simp only [width] at stop
    by_cases low : k<o+width l
    · simpa only [leftPair,←sz,ite_eq_left low] using a.2 i j k oi ij jk low mark
    by_cases high : o+width l ≤ i
    · simpa only [leftPair,←sz,ite_eq_right low,ite_eq_left high] using
        b.2 i j k high ij jk (by omega) mark
    · simp [leftPair,←sz,low,high]

private theorem sym {A o t u} (h : survey A o t u) : survey A o u t :=
  ⟨h.1.symm,fun i j k oi ij jk st mk => (h.2 i j k oi ij jk (h.1 ▸ st) mk).symm⟩

private theorem apart {A o l r L R} (h : survey A o (.fork l r) (.fork L R))
    (order : width l < width L) : ∀ a,o ≤ a → a<o+width (.fork l r) → ¬A a := by
  let b:=o+width l; let c:=o+width L; let n:=o+width (.fork l r)
  have ob : o<b := by dsimp [b]; have:=positive l; omega
  have bc : b<c := by dsimp [b,c]; omega
  have cn : c<n := by
    dsimp [c,n,width]; have t:=h.1; simp only [width] at t; have:=positive R; omega
  have bad (i j k : ℕ) (oi : o ≤ i) (ib : i<b) (bj : b ≤ j) (jc : j<c) (ck : c ≤ k)
      (kn : k<n) (mk : A i ∨ A j ∨ A k) : False := by
    have z:=h.2 i j k oi (by omega) (by omega) kn mk
    have hb : ¬k<o+width l := by change ¬k<b; omega
    have hc : ¬k<o+width L := by change ¬k<c; omega
    have hi : ¬o+width L ≤ i := by change ¬c ≤ i; omega
    change i < o+width l at ib
    change o+width l ≤ j at bj
    change j < o+width L at jc
    simp [leftPair,hb,hc,not_le.mpr ib,hi,not_lt.mpr bj,jc] at z
  intro a oa an ma; by_cases ab : a<b; · exact bad a b c oa ab le_rfl bc le_rfl cn (Or.inl ma)
  by_cases ac : a<c
  · exact bad o a c le_rfl ob (by omega) ac le_rfl cn (Or.inr (Or.inl ma))
  · exact bad o b a le_rfl ob le_rfl bc (by omega) an (Or.inr (Or.inr ma))

/-- **The complete anchored-triple fiber consists exactly of rebracketings of blind clades.**
The two ordered full binary parses use the same distinct leaf positions
starting at $o$, and $A$ is any anchor predicate. They have the same width
and all their anchored triple answers agree exactly when they coincide
outside subtrees containing no anchor, where the ordered leaf positions may
have arbitrary full binary associations. This includes a single anchor or
no anchors at all; no compatibility data from unobserved triples are given.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered binary shapes. The anchored comparison fiber is local. Proved here. -/
theorem fiber (A : ℕ → Prop) (o : ℕ) (t u : Tree) : survey A o t u ↔ Outside A o t u := by
  refine ⟨?_,forward⟩; intro obs; induction t generalizing u o with
  | tip => cases u with
    | tip => exact .tip _
    | fork L R => have e:=obs.1; simp [width] at e; have:=positive L; have:=positive R; omega
  | fork l r ih jh =>
    by_cases em : ∀ i,o ≤ i → i<o+width (.fork l r) → ¬A i
    · exact .blind obs.1 em
    cases u with
    | tip => have e:=obs.1; simp [width] at e; have:=positive l; have:=positive r; omega
    | fork L R =>
      have ls : width l=width L := by
        rcases lt_trichotomy (width l) (width L) with lo|eq|hi
        · exact (em (apart obs lo)).elim
        · exact eq
        · exact (em (fun i oi last => apart (sym obs) hi i oi (obs.1 ▸ last))).elim
      have e:=obs.1; simp only [width] at e
      refine .fork ls (ih _ _ ⟨ls,?_⟩) (jh _ _ ⟨by omega,?_⟩)
      · intro i j k oi ij jk stop mark
        have z:=obs.2 i j k oi ij jk (by simp only [width]; omega) mark
        simpa only [leftPair,←ls,ite_eq_left stop] using z
      · intro i j k oi ij jk stop mark
        have z:=obs.2 i j k (by omega) ij jk (by simp only [width]; omega) mark
        have big : ¬k<o+width l := by omega
        simpa only [leftPair,←ls,ite_eq_right big,ite_eq_left oi] using z

/-- **Only blind clades of width at most two are allowed by the rigidity condition.**
For a shape with leaves beginning at $o$, inspect every subtree. If it has
more than two leaves it must contain at least one anchor from $A$. The
condition imposes no anchor requirement on a terminal or a cherry.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered parse subtrees. The anchor condition is local. Defined here. -/
def covered (A : ℕ → Prop) (o : ℕ) : Tree → Prop
  | .tip => True
  | .fork l r => (2<width (.fork l r) → ∃ i,o ≤ i ∧ i<o+width (.fork l r) ∧ A i) ∧
      covered A o l ∧ covered A (o+width l) r

private theorem unitTip (t : Tree) (sz : width t = 1) : t=.tip := by
  cases t with
  | tip => rfl
  | fork l r => simp only [width] at sz; have:=positive l; have:=positive r; omega

private theorem small {t u : Tree} (sz : width t = width u) (low : width t ≤ 2) : u=t := by
  cases t with
  | tip => exact unitTip u sz.symm
  | fork l r =>
    have a:=positive l; have b:=positive r; simp only [width] at sz low
    cases u with
    | tip => simp only [width] at sz; omega
    | fork L R =>
      have c:=positive L; have d:=positive R; simp only [width] at sz
      rw [unitTip L (by omega),unitTip R (by omega),unitTip l (by omega),unitTip r (by omega)]

private theorem alt (t : Tree) (large : 2 < width t) : ∃ u,width u=width t ∧ u≠t := by
  cases t with
  | tip => simp [width] at large
  | fork l r =>
    cases l with
    | fork a b =>
      refine ⟨.fork a (.fork b r),by simp [width,Nat.add_assoc],?_⟩
      intro eq; have e:=congrArg width (Tree.fork.inj eq).1; simp only [width] at e
      have:=positive b; omega
    | tip =>
      cases r with
      | tip => simp [width] at large
      | fork a b =>
        exact ⟨.fork (.fork .tip a) b,by simp [width,Nat.add_assoc],by simp⟩

/-- **Anchored triples determine the parse exactly when every large clade has an anchor.**
A finite ordered full binary parse uses distinct leaf positions starting at
$o$. Among all shapes with the same width and all the same triple answers
whenever at least one of the three names is anchored, it is unique if and
only if every subtree with three or more leaves contains an anchor. A blind
large clade therefore gives an actual distinct competing shape, not merely
a missing entry in a triple table.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. The exact rigidity criterion is local. Proved here. -/
theorem unique (A : ℕ → Prop) (o : ℕ) (t : Tree) :
    (∀ u,survey A o t u → u=t) ↔ covered A o t := by
  classical
  have id' (x : Tree) (s : ℕ) := (fiber A s x x).mp ⟨rfl,fun _ _ _ _ _ _ _ _ => rfl⟩
  constructor
  · intro only; induction t generalizing o with
    | tip => trivial
    | fork l r ih jh =>
      refine ⟨?_,ih o ?_,jh (o+width l) ?_⟩
      · intro large; by_contra no
        obtain ⟨u,n,ne⟩:=alt (.fork l r) large
        exact ne (only u (forward (.blind n.symm (fun i oi en m => no ⟨i,oi,en,m⟩))))
      · intro u h; have k:=only (.fork u r) (forward (.fork h.1 ((fiber ..).mp h) (id' r _)))
        exact (Tree.fork.inj k).1
      · intro u h; have k:=only (.fork l u) (forward (.fork rfl (id' l _) ((fiber ..).mp h)))
        exact (Tree.fork.inj k).2
  · intro ok u obs; have sim:=(fiber A o t u).mp obs; clear obs
    induction sim with
    | @blind o t u sz no =>
      by_cases low : width t ≤ 2; · exact small sz low
      cases t with
      | tip => simp [width] at low
      | fork l r => obtain ⟨i,oi,stop,m⟩:=ok.1 (by omega); exact (no i oi stop m).elim
    | tip => rfl
    | fork _ _ _ left right => rw [left ok.2.1,right ok.2.2]

end AnchorClade
