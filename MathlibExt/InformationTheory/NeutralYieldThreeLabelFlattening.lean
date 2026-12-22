/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Equal-yield filtering under two conditional atom caps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan bounds source atoms for min-entropy. This joint filter
design equalizes yields, not the two conditional laws, and enforces the cap on both.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.NeutralYieldThreeLabelFlattening
open Finset

/-- **A source-independent filter with equal yield and two conditional atom caps.**
The acceptance probability at label $i$ is $f_i$, the same under both priors.
Both total acceptance probabilities must equal the positive number $y$. Each
retained atom, after normalizing by $y$, may have mass at most $h$. The larger
of the two unnormalized atom masses suffices for this check.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan imposes upper bounds on point probabilities. This filter
constrains both retained source laws while equalizing their total probability of acceptance. -/
def fits (p q : Fin 3 → ℝ) (h y : ℝ) (f : Fin 3 → ℝ) : Prop :=
  0<y ∧ (∑ i,p i*f i)=y ∧ (∑ i,q i*f i)=y ∧
    ∀ i,f i∈Set.Icc (0:ℝ) 1 ∧ max (p i) (q i)*f i≤h*y

/-- **Projecting zero onto a scalar interval gives the unique best equal-yield filter.**
For two positive normalized priors form their cross product $d$. In the
nondegenerate labeling below its first two coordinates are positive and its last
is negative. Every filter divided by its yield lies on the line $1+t d$.
Conditional caps restrict $t$ to the displayed interval; if it is empty no such
filter exists. Otherwise choose its point nearest zero. The reciprocal largest
coordinate of that normalized filter is the maximum common yield, and only one
filter attains it. No equality of the two conditional laws is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan models weak sources through atom caps. The common filter,
yield constraint and explicit optimum for two input laws are derived here. -/
theorem optimum (p q : Fin 3 → ℝ) (h : ℝ) (pos : ∀ i, 0 < p i ∧ 0 < q i)
    (mass : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1) :
    let d : Fin 3 → ℝ := ![p 1*q 2-p 2*q 1,p 2*q 0-p 0*q 2,p 0*q 1-p 1*q 0]
    let u := fun i ↦ h/max (p i) (q i); let z := fun (t : ℝ) i ↦ 1+t*d i
    let l := max (max (-1/d 0) (-1/d 1)) ((u 2-1)/d 2)
    let r := min (min ((u 0-1)/d 0) ((u 1-1)/d 1)) (-1/d 2)
    let c := max l (min 0 r); let M := fun t ↦ max (max (z t 0) (z t 1)) (z t 2)
    0<d 0 → 0<d 1 → d 2 < 0 →
      ((∃ y f,fits p q h y f) ↔ l≤r) ∧ (l≤r →
        IsGreatest {y | ∃ f,fits p q h y f} (1/M c) ∧
          ∀ f,fits p q h (1/M c) f → ∀ i,f i=z c i/M c) := by
  intro d u z l r c M d0 d1 d2
  have pz t : (∑ i,p i*z t i)=1 ∧ (∑ i,q i*z t i)=1 := by
    obtain ⟨a,b⟩ := mass; simp only [Fin.sum_univ_three] at a b ⊢; dsimp [z,d]; constructor
    · linear_combination a
    · linear_combination b
  have band t : (∀ i,z t i∈Set.Icc (0:ℝ) (u i)) ↔ l≤t ∧ t≤r := by
    have plus (x v : ℝ) (px : 0<x) : 1+t*x∈Set.Icc 0 v ↔ -1/x≤t ∧ t≤(v-1)/x := by
      rw [Set.mem_Icc,div_le_iff₀ px,le_div_iff₀ px]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    have minus : 1+t*d 2∈Set.Icc 0 (u 2) ↔ (u 2-1)/d 2≤t ∧ t≤ -1/d 2 := by
      rw [Set.mem_Icc,div_le_iff_of_neg d2,le_div_iff_of_neg d2]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    change _ ↔ max _ _≤t ∧ t≤min _ _; simp only [max_le_iff,le_min_iff]; constructor
    · intro ok
      exact ⟨⟨⟨((plus _ _ d0).mp (ok 0)).1,
          ((plus _ _ d1).mp (ok 1)).1⟩,(minus.mp (ok 2)).1⟩,
        ⟨⟨((plus _ _ d0).mp (ok 0)).2,((plus _ _ d1).mp (ok 1)).2⟩,(minus.mp (ok 2)).2⟩⟩
    · rintro ⟨⟨⟨a,b⟩,g⟩,⟨⟨e,f⟩,k⟩⟩ i; fin_cases i
      · exact (plus _ _ d0).mpr ⟨a,e⟩
      · exact (plus _ _ d1).mpr ⟨b,f⟩
      · exact minus.mpr ⟨g,k⟩
  have attained t : ∃ i,M t=z t i := by
    dsimp only [M]; rcases le_total (max (z t 0) (z t 1)) (z t 2) with H|H
    · exact ⟨2,max_eq_right H⟩
    · rw [max_eq_left H]; rcases le_total (z t 0) (z t 1) with h|h
      · exact ⟨1,max_eq_right h⟩
      · exact ⟨0,max_eq_left h⟩
  have bound t i : z t i≤M t := by fin_cases i <;> dsimp only [M] <;> grind
  have pm t : 0<M t := by
    rcases le_total 0 t with a|a
    · exact lt_of_lt_of_le (by dsimp [z]; nlinarith only [mul_nonneg a d0.le] : 0<z t 0) (bound t 0)
    · have w : 0 < z t 2 := by dsimp [z]; nlinarith only [mul_nonneg_of_nonpos_of_nonpos a d2.le]
      exact lt_of_lt_of_le w (bound t 2)
  have best t (lo : l≤t) (hi : t≤r) (ne : t≠c) : M c<M t := by
    obtain ⟨i,eq⟩ := attained c
    by_cases right : c < t
    · have nr : 0≤r := by
        by_contra! neg
        have b : r≤c := by
          dsimp only [c]; rw [min_eq_right neg.le]; exact le_max_right ..
        linarith only [hi,right,b]
      have nc : 0≤c := by dsimp only [c]; rw [min_eq_left nr]; exact le_max_right ..
      have w : z c 2≤z c 0 := by
        dsimp [z]; nlinarith only [mul_nonneg nc (sub_nonneg.mpr (le_trans d2.le d0.le))]
      have inc j (p : 0<d j) : z c j<z t j := by
        dsimp only [z]; linarith only [mul_pos (sub_pos.mpr right) p]
      fin_cases i
      · exact eq ▸ lt_of_lt_of_le (inc 0 d0) (bound t 0)
      · exact eq ▸ lt_of_lt_of_le (inc 1 d1) (bound t 1)
      · exact eq ▸ lt_of_le_of_lt w ((inc 0 d0).trans_le (bound t 0))
    · have tc : t < c := lt_of_le_of_ne (le_of_not_gt right) ne
      have nl : l≤0 := by
        by_contra! pos; have eq : c=l := max_eq_left ((min_le_left 0 r).trans pos.le)
        rw [eq] at tc; exact tc.not_ge lo
      have nc : c≤0 := max_le nl (min_le_left 0 r)
      have w j (pj : 0≤d j) : z c j≤z c 2 := by
        dsimp [z]; nlinarith only
          [mul_nonneg_of_nonpos_of_nonpos nc (sub_nonpos.mpr (le_trans d2.le pj))]
      have inc : z c 2<z t 2 := by
        dsimp [z]; nlinarith only [mul_pos_of_neg_of_neg (sub_neg.mpr tc) d2]
      fin_cases i <;> rw [eq]
      · exact (w 0 d0.le).trans_lt (inc.trans_le (bound t 2))
      · exact (w 1 d1.le).trans_lt (inc.trans_le (bound t 2))
      · exact inc.trans_le (bound t 2)
  have line y f (ok : fits p q h y f) : ∃ t,l≤t ∧ t≤r ∧ (∀ i,f i=y*z t i) ∧ y*M t≤1 := by
    obtain ⟨py,P,Q,box⟩ := ok; let t := (f 2-y)/(y*d 2)
    have two : f 2-y=y*t*d 2 := by dsimp [t]; field_simp [py.ne',d2.ne]
    obtain ⟨p1,q1⟩ := mass; rw [Fin.sum_univ_three] at P Q p1 q1
    have da : d 0=p 1*q 2-p 2*q 1 := rfl
    have db : d 1=p 2*q 0-p 0*q 2 := rfl
    have dc : d 2=p 0*q 1-p 1*q 0 := rfl
    rw [dc] at two
    have form i : f i=y*z t i := by
      fin_cases i
      · change f 0=y*(1+t*d 0)
        apply mul_right_cancel₀ d2.ne; rw [da,dc]
        linear_combination q 1*(P-y*p1)-p 1*(Q-y*q1)+(p 1*q 2-p 2*q 1)*two
      · change f 1=y*(1+t*d 1)
        apply mul_right_cancel₀ d2.ne; rw [db,dc]
        linear_combination p 0*(Q-y*q1)-q 0*(P-y*p1)+(p 2*q 0-p 0*q 2)*two
      · change f 2=y*(1+t*d 2); rw [dc]; linear_combination two
    have bb := (band t).mp (fun i ↦ by
      have g := box i; rw [form i] at g
      have pmx : 0<max (p i) (q i) := lt_of_lt_of_le (pos i).1 (le_max_left ..)
      refine ⟨(mul_nonneg_iff_of_pos_left py).mp g.1.1,(le_div_iff₀ pmx).mpr ?_⟩
      apply (mul_le_mul_iff_left₀ py).mp; linear_combination g.2)
    obtain ⟨i,e⟩ := attained t; exact ⟨t,bb.1,bb.2,form,by rw [e,←form]; exact (box i).1.2⟩
  have make (lr : l≤r) : fits p q h (1/M c) (fun i ↦ z c i/M c) := by
    have bc := (band c).mpr (show l≤c ∧ c≤r by exact ⟨le_max_left ..,max_le lr (min_le_right ..)⟩)
    have m0 := pm c; refine ⟨div_pos zero_lt_one m0,?_,?_,?_⟩
    · simp only [←mul_div_assoc,←sum_div,(pz c).1]
    · simp only [←mul_div_assoc,←sum_div,(pz c).2]
    · intro i; have mx : 0<max (p i) (q i) := lt_of_lt_of_le (pos i).1 (le_max_left ..)
      refine ⟨⟨div_nonneg (bc i).1 m0.le,(div_le_one m0).mpr (bound c i)⟩,?_⟩
      rw [←mul_div_assoc,mul_one_div,div_le_div_iff_of_pos_right m0,mul_comm]
      exact (le_div_iff₀ mx).mp (bc i).2
  constructor
  · constructor
    · rintro ⟨y,f,h⟩; obtain ⟨t,l,r,_⟩ := line y f h; exact l.trans r
    · exact fun lr ↦ ⟨_,_,make lr⟩
  · intro lr; refine ⟨⟨⟨_,make lr⟩,?_⟩,?_⟩
    · rintro y ⟨f,h⟩; obtain ⟨t,l,r,_,z⟩ := line y f h; apply (le_div_iff₀ (pm c)).mpr
      by_cases ne : t=c
      · simpa [ne] using z
      · exact le_trans (mul_le_mul_of_nonneg_left (best t l r ne).le h.1.le) z
    · intro f h i; obtain ⟨t,l,r,form,z⟩ := line _ f h
      have eq : t=c := by
        by_contra ne; have m := best t l r ne
        rw [one_div_mul_eq_div,(div_le_one (pm c))] at z; linarith
      rw [eq] at form; rw [form i,one_div_mul_eq_div]

end MathlibExt.InformationTheory.NeutralYieldThreeLabelFlattening
