/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Which dependences make a pair of binary readouts no more informative than its better bit?**
Under the two hypotheses let the marginal success chances be $(p,q)$ and $(r,s)$. Orient and
order the bits so that their gains satisfy $0\le y=q-s\le x=p-r$. All four probabilities are
in $[0,1]$. Let $t$ be the difference of the two joint-success probabilities. Its feasible
interval is the difference of their Fréchet intervals. The joint total variation is $x$ plus
the distances of $t$ from $[y,x]$ and from $[0,x+y]$. Some feasible dependence attains $x$,
and exactly the feasible $t$ in $[y,x]$ do. Thus the whole range of equally uninformative
dependences is determined, including when one or both marginal gains vanish.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.2, p. 329, poses testing for binary pairs with uniform
marginals. Proved here: the dependence and total-variation envelope for arbitrary margins.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_binary_test_dependence_envelope (p q r s : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (inc : s ≤ q) (ord : q - s ≤ p - r) :
    let x := p-r; let y := q-s
    let L := fun u v : ℝ => max 0 (u+v-1); let U := fun u v : ℝ => min u v
    let I := Set.Icc (L p q-U r s) (U p q-L r s)
    let F := fun t : ℝ => (|t|+|x-t|+|y-t|+|t-(x+y)|)/2
    let D := fun a b t : ℝ => max (a-t) 0+max (t-b) 0
    (∀ t,t∈I ↔ ∃ i∈Set.Icc (L p q) (U p q),∃ j∈Set.Icc (L r s) (U r s),t=i-j) ∧
      (∀ t,F t=x+D y x t+D 0 (x+y) t) ∧
      (∀ t,x≤F t ∧ (F t=x ↔ t∈Set.Icc y x)) ∧ ∃ t∈I,F t=x := by
  intro x y L U I F D
  have yn : 0≤y := sub_nonneg.mpr inc; have xy : y≤x := ord
  have nn a b (a' : a∈Set.Icc (0:ℝ) 1) (b' : b∈Set.Icc (0:ℝ) 1) : L a b≤U a b := by
    dsimp only [L,U]; rw [max_le_iff]; simp only [le_min_iff]; constructor
    · exact ⟨a'.1,b'.1⟩
    · constructor <;> linarith only [a'.2,b'.2]
  have first := nn _ _ hp hq; have second := nn _ _ hr hs
  have feasible t : t∈I ↔ ∃ i∈Set.Icc (L p q) (U p q),∃ j∈Set.Icc (L r s) (U r s),t=i-j := by
    constructor
    · rintro ⟨lo,hi⟩; let j := max (L r s) (L p q-t)
      have jl : L r s≤j := le_max_left _ _; have tl : L p q-t≤j := le_max_right _ _
      have ju : j≤U r s := max_le second (by linarith only [lo])
      have tu : j≤U p q-t := max_le (by linarith only [hi]) (by linarith only [first])
      exact ⟨j+t,⟨by linarith only [tl],by linarith only [tu]⟩,j,⟨jl,ju⟩,by ring⟩
    · rintro ⟨i,hi,j,hj,rfl⟩; exact ⟨by linarith only [hi.1,hj.2],by linarith only [hi.2,hj.1]⟩
  have dist a b t (ab : a≤b) : |t-a|+|b-t|=b-a+2*D a b t := by
    dsimp only [D]; rcases le_total t a with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr (h.trans ab)),
        max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr (h.trans ab))]; ring
    · rcases le_total t b with l|l
      · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr l),
          max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr l)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr l),
          max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr l)]; ring
  have form t : F t=x+D y x t+D 0 (x+y) t := by
    have a := dist y x t xy; have b := dist 0 (x+y) t (by linarith only [xy,yn]); rw [sub_zero] at b
    dsimp only [F]; rw [abs_sub_comm y t,abs_sub_comm t (x+y)]; linarith only [a,b]
  have char t : x≤F t ∧ (F t=x ↔ t∈Set.Icc y x) := by
    rw [form]; have pos a b : 0≤D a b t := add_nonneg (le_max_right _ _) (le_max_right _ _)
    refine ⟨by linarith only [pos y x,pos 0 (x+y)],⟨?_,?_⟩⟩
    · intro h; have z : D y x t≤0 := by linarith only [h,pos 0 (x+y)]
      change max (y-t) 0+max (t-x) 0≤0 at z
      constructor <;> linarith only [z,le_max_left (y-t) 0,le_max_left (t-x) 0,
        le_max_right (y-t) 0,le_max_right (t-x) 0]
    · rintro ⟨a,b⟩; dsimp only [D]
      rw [max_eq_right (sub_nonpos.mpr a),max_eq_right (sub_nonpos.mpr b),
        max_eq_right (sub_nonpos.mpr (yn.trans a)),
        max_eq_right (by linarith only [b,yn] : t-(x+y)≤0)]; ring
  have low : L p q-U r s≤x := by
    dsimp only [L,U,x]; simp only [max_def,min_def]
    split_ifs <;> linarith [hp.2,hq.2,hr.1,hs.1]
  have high : y≤U p q-L r s := by
    dsimp only [L,U,y]; simp only [max_def,min_def]
    split_ifs <;> linarith [hp.1,hq.2,hr.1,hr.2,hs.1,hs.2]
  let t := max y (L p q-U r s)
  have h : t∈Set.Icc y x := ⟨le_max_left _ _,max_le xy low⟩
  exact ⟨feasible,form,char,t,⟨le_max_right _ _,max_le high (by linarith only [first,second])⟩,
    (char t).2.mpr h⟩

end InformationTheory
