/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity



/-- **Alternating pointer path.** From a vertex in a finite vertex set, use one of two
successor tables to choose the next vertex and switch tables at every step. The path lists
the next $k$ vertices, not the initial vertex. A true initial turn selects the first table.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 8, construction in the proof of Theorem 8.5, pp. 101–102. -/
def alternatingPointerPath {n : ℕ} (a b : Fin n → Fin n) (start : Fin n) :
    (k : ℕ) → Bool → (Fin k → Fin n)
  | 0, _ => Fin.elim0
  | k+1, turn => let x := if turn then a start else b start
                 Fin.cons x (alternatingPointerPath a b x k (!turn))
private def consistent {n : ℕ} (next : Fin n → Fin n) (start : Fin n) :
    (k : ℕ) → Bool → (Fin k → Fin n) → Prop
  | 0, _, _ => True
  | k+1, turn, p => (turn = true → p 0 = next start) ∧
      consistent next (p 0) k (!turn) (Fin.tail p)
/-- **Alternating monotone formula on paths.** The leaves are labeled by a Boolean value for
each sequence of $k$ vertices from a finite set. At an AND level all child values must be
true; at an OR level one true child suffices. Levels alternate; true selects AND at the root.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 8, construction in the proof of Theorem 8.5, pp. 101–102. -/
noncomputable def alternatingPathFormula {n : ℕ} : (k : ℕ) → Bool → ((Fin k → Fin n) → Bool) → Bool
  | 0, _, v => v Fin.elim0
  | k+1, true, v => by
    classical exact decide (∀ i, alternatingPathFormula k false (fun p => v (Fin.cons i p)))
  | k+1, false, v => by
    classical exact decide (∃ i, alternatingPathFormula k true (fun p => v (Fin.cons i p)))

/-- **Pointer chasing as a monotone search problem.** On a nonempty finite set choose a
starting vertex, two pointer tables $a,b$, and a length $k$. Follow $a,b$ alternately, starting
with $a$. Leaves of a depth-$k$ formula are all length-$k$ vertex strings; the gates alternate
between AND and OR starting with AND, each branching over all next vertices. Alice writes zero
on exactly the leaves consistent with her steps and Bob writes one on exactly those consistent
with his. The formula evaluates to zero on Alice's table and one on Bob's. The only leaf where
Alice writes zero and Bob writes one is the actual pointer path. Thus any solution of the
monotone search problem (find such a leaf) determines the entire path.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 8, construction in the proof of Theorem 8.5, pp. 101–102.
This formalizes the reduction used for the depth hierarchy, not the pointer-chasing lower bound. -/
theorem pointer_chasing_monotone_search {n : ℕ} (start : Fin n) (k : ℕ) :
    ∃ (L R : (Fin n → Fin n) → (Fin k → Fin n) → Bool), ∀ a b,
      alternatingPathFormula k true (L a) = false ∧ alternatingPathFormula k true (R b) = true ∧
      ∀ p, (L a p = false ∧ R b p = true) ↔ p = alternatingPointerPath a b start k true := by
  classical
  refine ⟨fun tab p => !decide (consistent tab start k true p),
    fun tab p => decide (consistent tab start k false p),?_⟩
  intro a b
  let left (x : Fin n) (d : ℕ) (t : Bool) (p : Fin d → Fin n) := !decide (consistent a x d t p)
  let right (x : Fin n) (d : ℕ) (t : Bool) (p : Fin d → Fin n) := decide (consistent b x d (!t) p)
  have lower (x d t) : alternatingPathFormula d t (left x d t) = false := by
    induction d generalizing x t with
    | zero =>
      dsimp only [alternatingPathFormula,left]
      rw [decide_eq_true (show consistent a x 0 t Fin.elim0 from trivial)]; rfl
    | succ d ih =>
      cases t
      · simp only [alternatingPathFormula,decide_eq_false_iff_not,not_exists]; intro v
        simpa [left,consistent] using Bool.eq_false_iff.mp (ih v true)
      · simp only [alternatingPathFormula,decide_eq_false_iff_not,not_forall]; refine ⟨a x,?_⟩
        simpa [left,consistent] using Bool.eq_false_iff.mp (ih (a x) false)
  have upper (x d t) : alternatingPathFormula d t (right x d t) = true := by
    induction d generalizing x t with
    | zero =>
      dsimp only [alternatingPathFormula,right]
      exact decide_eq_true (show consistent b x 0 (!t) Fin.elim0 from trivial)
    | succ d ih =>
      cases t
      · simp only [alternatingPathFormula,decide_eq_true_eq]; refine ⟨b x,?_⟩
        simpa [right,consistent] using ih (b x) true
      · simp only [alternatingPathFormula,decide_eq_true_eq]; intro v
        simpa [right,consistent] using ih v false
  have unique (x d t) (p : Fin d → Fin n) : (consistent a x d t p ∧ consistent b x d (!t) p) ↔
      p = alternatingPointerPath a b x d t := by
    induction d generalizing x t with
    | zero => simp [consistent,Subsingleton.elim p (alternatingPointerPath a b x 0 t)]
    | succ d ih =>
      have parts (u : Fin n) (q : Fin d → Fin n) : p = Fin.cons u q ↔ p 0 = u ∧ Fin.tail p = q := by
        constructor
        · rintro rfl; simp
        · rintro ⟨hb,ht⟩; rw [← hb, ← ht,Fin.cons_self_tail]
      cases t <;> simp only [alternatingPointerPath,parts,consistent,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,
        false_implies,true_implies,true_and,ite_false,ite_true]
      · constructor
        · rintro ⟨h,e,h'⟩; exact ⟨e,(ih _ true _).mp (e ▸ And.intro h h')⟩
        · rintro ⟨e,h⟩; obtain ⟨u,v⟩ := (ih _ true _).mpr h; exact ⟨e ▸ u,e,e ▸ v⟩
      · constructor
        · rintro ⟨⟨e,h⟩,h'⟩; exact ⟨e,(ih _ false _).mp (e ▸ And.intro h h')⟩
        · rintro ⟨e,h⟩; obtain ⟨u,v⟩ := (ih _ false _).mpr h; exact ⟨⟨e,e ▸ u⟩,e ▸ v⟩
  refine ⟨lower start k true,upper start k true,?_⟩
  intro p; simpa using unique start k true p

end MathlibExt.Computability.CommunicationComplexity
