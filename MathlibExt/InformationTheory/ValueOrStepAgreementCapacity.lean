/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

/-!
# Alternative value and forward-increment comparisons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes codes built from polynomial evaluations. The
two-mode comparison and its exact finite ambiguity capacity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ValueOrStepAgreementCapacity
open Finset Polynomial

/-- **Comparison at a key where either the value or its forward step may match.**
Use the difference word $f=p-q$. A key passes the value check when this difference
vanishes, or the increment check when its value is unchanged one unit later. The
reader need not label which of the two checks passed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomials by evaluations. This permissive local
test using values or successive increments is defined here. -/
def passes (f : ℝ[X]) (x : ℝ) := f.eval x=0 ∨ f.eval (x+1)=f.eval x

/-- **The exact number of value-or-step coincidences at degree $d$ is $2d-1$.**
The difference word has positive degree at most $d$. Bound the number of distinct
passing real keys, with no genericity of the coefficients. For every positive $d$
a real word of degree exactly $d$ realizes the bound. Its construction yields $d$
value hits and $d-1$ further step hits, not a double count of the same keys. Constant
differences are excluded because their increment check passes at every key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation symbols. The sharp
value-or-increment coincidence bound and the interlacing realization are derived here. -/
theorem capacity (d : ℕ) (hd : 0 < d) :
    IsGreatest {n : ℕ | ∃ f : ℝ[X],0<f.natDegree ∧ f.natDegree≤d ∧
      ∃ S : Finset ℝ,S.card=n ∧ ∀ x∈S,passes f x} (2*d-1) := by
  classical
  let Δ := fun f : ℝ[X] ↦ taylor 1 f-f
  have diff f x : (Δ f).eval x=f.eval (x+1)-f.eval x := by simp [Δ,taylor_apply]
  have nz (f : ℝ[X]) (pos : 0<f.natDegree) : Δ f≠0 := by
    intro z; have periodic x := congrArg (eval x) z
    simp only [diff,eval_zero,sub_eq_zero] at periodic
    have same (n : ℕ) : f.eval (n:ℝ)=f.eval 0 := by induction n with
                                                      | zero => simp
                                                      | succ k ih => rw [Nat.cast_succ,periodic,ih]
    have e : f=C (f.eval 0) := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun i : Fin (f.natDegree+1) ↦ (i.val:ℝ))
      · intro i j h; change (i.val:ℝ)=j.val at h; exact Fin.ext (by exact_mod_cast h)
      · intro i; simpa using same i
      · simp
    rw [e,natDegree_C] at pos; omega
  constructor
  · let root := fun i : ℕ ↦ 2*(i:ℝ); let V := (range d).image root
    have inj : Function.Injective root := by
      intro i j h; dsimp [root] at h; exact_mod_cast (by linarith : (i:ℝ)=j)
    let f := ∏ x∈V,(X-C x : ℝ[X]); have cv : V.card=d := by simp [V,card_image_of_injective _ inj]
    have deg : f.natDegree=d := by
      dsimp [f]; rw [natDegree_prod _ _ (fun x _ ↦ (monic_X_sub_C x).ne_zero)]
      simpa using cv
    have hit i (hi : i<d) : f.eval (root i)=0 := by
      dsimp [f]; rw [eval_prod]; apply prod_eq_zero (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩); simp
    have middle i (hi : i<d-1) : ∃ x∈Set.Ioo (root i) (root i+1),(Δ f).eval x=0 := by
      let x := root i; let y := x+1; let g := fun t ↦ (Δ f).eval t
      have step : y+1=root (i+1) := by dsimp [x,y,root]; push_cast; ring
      have nx : f.eval y≠0 := by
        dsimp [f]; rw [eval_prod]; apply prod_ne_zero_iff.mpr; intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv; simp only [eval_sub,eval_X,eval_C,sub_ne_zero]
        dsimp [x,y,root]; intro eq; have eq' : 2*(i:ℤ)+1=2*j := by exact_mod_cast eq
        omega
      have first : g x=f.eval y := by dsimp only [g]; rw [diff,hit i (by omega),sub_zero]
      have last : g y= -(f.eval y) := by
        dsimp only [g]; rw [diff,step,hit (i+1) (by omega),zero_sub]
      have xy : x≤y := by dsimp [y]; linarith
      have cont : ContinuousOn g (Set.Icc x y) := (Δ f).continuous.continuousOn
      rcases lt_or_gt_of_ne nx with q|q
      · exact intermediate_value_Ioo xy cont (show (0:ℝ)∈Set.Ioo (g x) (g y) by
          rw [first,last]; constructor <;> linarith)
      · exact intermediate_value_Ioo' xy cont (show (0:ℝ)∈Set.Ioo (g y) (g x) by
          rw [first,last]; constructor <;> linarith)
    choose t h using (fun i : Fin (d-1) ↦ middle i i.isLt)
    let T := univ.image t
    have loc i : root (i:Fin (d-1))<t i ∧ t i<root i+1 := (h i).1
    have independent : Function.Injective t := by
      intro i j eq; apply le_antisymm <;> by_contra! ne
      · have u := loc i; have v := loc j
        have l : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from ne)
        dsimp [root] at u v; linarith
      · have u := loc i; have v := loc j
        have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ne)
        dsimp [root] at u v; linarith
    have dis : Disjoint V T := by
      apply disjoint_left.mpr; intro x hx hy; obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      obtain ⟨i,_,eq⟩ := mem_image.mp hy
      have u := loc i; rw [eq] at u; dsimp [root] at u; rcases le_or_gt j i.val with l|l
      · have z : (j:ℝ) ≤ i.val := by exact_mod_cast l
        linarith
      · have z : (i.val:ℝ)+1≤j := by exact_mod_cast (show i.val+1≤j from l)
        linarith
    refine ⟨f,deg ▸ hd,deg.le,V∪T,?_,?_⟩
    · rw [card_union_of_disjoint dis,cv,card_image_of_injective _ independent,card_univ,
        Fintype.card_fin]; omega
    · intro x hx; rcases mem_union.mp hx with v|t'
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp v; exact .inl (hit _ (mem_range.mp hi))
      · obtain ⟨i,_,rfl⟩ := mem_image.mp t'; exact .inr (sub_eq_zero.mp (diff f _ ▸ (h i).2))
  · rintro n ⟨f,pos,cap,S,rfl,ok⟩; have non : f≠0 := by intro z; simp [z] at pos
    have nT : taylor 1 f≠0 := by
      intro z; have e := congrArg natDegree z; simp [natDegree_taylor] at e; omega
    have degreeEq : (taylor 1 f).degree=f.degree := by
      rw [degree_eq_natDegree non,degree_eq_natDegree nT,natDegree_taylor]
    have small := degree_sub_lt_left degreeEq nT (leadingCoeff_taylor 1 f)
    have lt : (Δ f).natDegree<f.natDegree :=
      (natDegree_lt_natDegree_iff (nz f pos)).mpr (small.trans_eq degreeEq)
    have z : f*Δ f≠0 := mul_ne_zero non (nz f pos)
    have bound := card_le_degree_of_subset_roots (p:=f*Δ f) (Z:=S) (by
      intro x hx; rw [mem_roots z]; rcases ok x hx with e|e <;> simp [IsRoot,eval_mul,diff,e])
    rw [natDegree_mul non (nz f pos)] at bound; omega

end MathlibExt.InformationTheory.ValueOrStepAgreementCapacity
