/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Tight arcs for two-dose cancellation ratios

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by event tests. These
relative loss readings compare two controlled pair-pooling experiments.
-/

@[expose] public section
namespace MathlibExt.Probability.TwoDoseCancellationTightArcs

/-- **Logarithmic contrast between two doubled-endpoint pooling losses.** Write
$x,y$ for base-two logarithms of positive masses of opposite sign. Doubling the
first mass or the second produces losses $\min(2\cdot2^x,2^y)$ and
$\min(2^x,2\cdot2^y)$. Their log ratio is $y-x$ clipped to $[-1,1]$.
Any common positive instrument gain on that pair disappears in the contrast.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using tests. Pair pooling,
endpoint doubling, and the resulting gain-independent log readings are introduced here. -/
def contrast (x y : ℝ) := max (-1) (min 1 (y-x))

/-- **Strong connectivity of the tight directed comparisons is exact for identification.**
There are finitely many masses. Every tested pair is available in both orientations. An
unsaturated comparison links both directions; at exactly one log unit only the direction from
smaller to larger is tight. Strictly saturated comparisons transmit no infinitesimal constraint.
All compatible mass vectors differ only by a common logarithmic shift exactly when every ordered
pair is connected by a directed tight path.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan's variation distance measures distinguishability. The
directed criterion for sparse, privately scaled cancellation probes is derived here. -/
theorem identify {I : Type*} [Finite I] (o : I) (E : I → I → Prop)
    (sym : ∀ i j, E i j → E j i) (x : I → ℝ) :
    let arc := fun i j ↦ E i j ∧ -1<x j-x i ∧ x j-x i≤1
    let fits := fun y : I → ℝ ↦ ∀ i j,E i j → contrast (x i) (x j)=contrast (y i) (y j)
    (∀ y,fits y → ∃ t : ℝ,∀ i,y i=x i+t) ↔ ∀ i j,Relation.ReflTransGen arc i j := by
  classical
  let _ := Fintype.ofFinite I
  intro arc fits
  constructor
  · intro unique; by_contra! h
    obtain ⟨s,t,miss⟩ := h
    let q := fun p : I × I ↦ if 1<x p.2-x p.1 then x p.2-x p.1-1 else 1
    have pos p : 0<q p := by dsimp only [q]; split <;> linarith
    obtain ⟨p,_,least⟩ := Finset.exists_min_image Finset.univ q ⟨(s,t),Finset.mem_univ _⟩
    let e := q p; have pe : 0<e := pos p
    let on := fun i ↦ Relation.ReflTransGen arc s i
    let shift := fun i ↦ if on i then e else 0
    let y := fun i ↦ x i+shift i
    have follow {i j} (a : arc i j) : on i → on j := fun r ↦ r.tail a
    have edge i j (ij : E i j) (ord : x i≤x j) : contrast (x i) (x j)=contrast (y i) (y j) := by
      rcases lt_trichotomy (x j-x i) 1 with l|eq|r
      · have a : arc i j := ⟨ij,by linarith,l.le⟩
        have b : arc j i := ⟨sym _ _ ij,by linarith,by linarith⟩
        have same : on i ↔ on j := ⟨follow a,follow b⟩
        have sh : shift i=shift j := by dsimp only [shift]; rw [same]
        dsimp only [contrast,y]; rw [sh]; congr 2; ring
      · have a : arc i j := ⟨ij,by linarith,eq.le⟩
        have le : shift i≤shift j := by dsimp only [shift]; split_ifs <;> grind [follow a]
        have ge : 1≤y j-y i := by dsimp only [y]; linarith only [eq,le]
        simp only [contrast,eq,min_self,min_eq_left ge]
      · have le := least (i,j) (Finset.mem_univ _); change e≤q (i,j) at le
        simp only [q,r,ite_true] at le
        have lo : 0≤shift j := by dsimp only [shift]; split_ifs <;> linarith
        have hi : shift i≤e := by dsimp only [shift]; split_ifs <;> linarith
        have ge : 1≤y j-y i := by dsimp only [y]; linarith only [lo,hi,le]
        simp only [contrast,min_eq_left r.le,min_eq_left ge]
    have fit : fits y := by
      intro i j ij; rcases le_total (x i) (x j) with l|r
      · exact edge i j ij l
      · have rev a b : contrast a b= -contrast b a := by dsimp only [contrast]; grind
        rw [rev (x i),rev (y i),edge j i (sym _ _ ij) r]
    obtain ⟨k,hk⟩ := unique y fit
    have hs := hk s; have ht := hk t; have here : on s := .refl
    simp only [y,shift,here,ite_true] at hs
    simp only [y,shift,show ¬on t from miss,ite_false] at ht
    linarith only [hs,ht,pe]
  · intro paths y obs
    have step i j (a : arc i j) : y i-x i≤y j-x j := by
      obtain ⟨ij,lo,hi⟩ := a; have h := obs i j ij; dsimp only [contrast] at h; grind
    have along {i j} (p : Relation.ReflTransGen arc i j) : y i-x i≤y j-x j := by
      induction p with
      | refl => rfl
      | tail _ a ih => exact ih.trans (step _ _ a)
    exact ⟨y o-x o,fun i ↦ by linarith only [along (paths i o),along (paths o i)]⟩

end MathlibExt.Probability.TwoDoseCancellationTightArcs
