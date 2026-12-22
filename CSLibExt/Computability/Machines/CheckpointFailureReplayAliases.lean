/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # Alternating gap aliases under checkpoint failure -/

@[expose] public section
namespace GapLoss
open Finset

/-- **The extra replay bill is the difference between merged and separate interval charges.**
Full replay in a gap of length $x$ costs $x(x-1)/2$. The polynomial convention also
allows positive rational lengths. A loss of two neighboring checkpoints merges
three consecutive gaps, not two independent pairs.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. Defined here. -/
def work (x : ℚ) := x*(x-1)/2

/-- **The only alternative layout rescales the two parities and exchanges their total lengths.**
The $n$ positive gaps and their order are unknown, with at least three gaps. Compare
all labeled single-checkpoint surcharges and total span. Either all gaps agree,
or the even gaps scale by the odd-to-even span ratio and odd gaps by its reciprocal.
Thus unscaled and scaled layouts exhaust the fiber; integer data retain only
integer-valued alternatives. One double-failure surcharge at the first two
checkpoints resolves the residual ambiguity without a single known absolute gap.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed cells. The spacing inverse is local. Proved here. -/
theorem layouts (n : Nat) (many : 3 ≤ n) (x y : Nat → ℚ)
    (xp : ∀ i < n, 0 < x i) (yp : ∀ i < n, 0 < y i) :
    let E := ∑ i ∈ (range n).filter (fun i => i%2=0),x i
    let O := ∑ i ∈ (range n).filter (fun i => i%2≠0),x i
    let total := fun (f : Nat → ℚ) => ∑ i ∈ range n,f i
    let loss := fun (f : Nat → ℚ) i => work (f i+f (i+1))-work (f i)-work (f (i+1))
    let triple := fun (f : Nat → ℚ) => work (f 0+f 1+f 2)-work (f 0)-work (f 1)-work (f 2)
    let data := total x=total y ∧ ∀ i,i+1<n → loss x i=loss y i
    let norm := fun (r : ℚ) i => if i%2=0 then r*x i else x i/r
    (data ↔ (∀ i < n,y i=x i) ∨ (∀ i < n,y i=norm (O/E) i)) ∧
      (data → triple x=triple y → ∀ i < n,y i=x i) := by
  intro E O total loss triple data norm
  have Epos : 0<E := sum_pos' (fun i m => (xp _ (mem_range.mp (mem_filter.mp m).1)).le)
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩,xp 0 (by omega)⟩
  have Opos : 0<O := sum_pos' (fun i m => (xp _ (mem_range.mp (mem_filter.mp m).1)).le)
    ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩,xp 1 (by omega)⟩
  have formula f i : loss f i=f i*f (i+1) := by dsimp [loss,work]; ring
  have sum r : total (norm r)=r*E+O/r := by
    dsimp only [total,norm]; rw [sum_ite,←mul_sum,←sum_div]
  have orig : total x=E+O := (sum_filter_add_sum_filter_not (range n) (fun i => i%2=0) x).symm
  have vecEq {f g : Nat → ℚ} (h : ∀ i<n,f i=g i) : total f=total g :=
    sum_congr rfl (fun i m => h i (mem_range.mp m))
  have propagate (eq : data) : ∃ r : ℚ,0<r ∧ ∀ i<n,y i=norm r i := by
    let r := y 0/x 0; have rp : 0<r := div_pos (yp _ (by omega)) (xp _ (by omega))
    refine ⟨r,rp,?_⟩; intro i hi; induction i with
    | zero => dsimp [norm,r]; simp [div_mul_cancel₀ _ (xp 0 (by omega)).ne']
    | succ i ih =>
      have h := eq.2 i hi; rw [formula,formula,ih (by omega)] at h
      have nz := (xp i (by omega)).ne'; by_cases even : i%2=0
      · have odd : (i+1)%2≠0 := by omega
        simp only [norm,even,ite_true] at h; simp only [norm,odd,ite_false]
        apply (eq_div_iff rp.ne').2; apply mul_left_cancel₀ nz; linear_combination -h
      · have next : (i+1)%2=0 := by omega
        simp only [norm,even,ite_false] at h; simp only [norm,next,ite_true]
        have u : (x i/r)*r=x i := div_mul_cancel₀ _ rp.ne'
        apply mul_left_cancel₀ nz; linear_combination -r*h - y (i+1)*u
  have conserve r (rp : 0<r) : total (norm r)=total x ↔ r=1 ∨ r=O/E := by
    rw [sum,orig]; constructor
    · intro h; have z : (r-1)*(r*E-O)=0 := by field_simp at h; linear_combination h
      rcases mul_eq_zero.mp z with e|e
      · exact Or.inl (sub_eq_zero.mp e)
      · exact Or.inr ((eq_div_iff Epos.ne').2 (sub_eq_zero.mp e))
    · rintro (rfl|rfl); · ring
      field_simp; ring
  have equip r (rp : 0<r) i : loss (norm r) i=loss x i := by
    rw [formula,formula]; dsimp only [norm]; split_ifs <;> first | omega | field_simp
  have classify : data ↔ (∀ i < n,y i=x i) ∨ ∀ i < n,y i=norm (O/E) i := by
    constructor
    · intro d; obtain ⟨r,rp,h⟩ := propagate d
      rcases (conserve r rp).1 ((vecEq h).symm.trans d.1.symm) with one|two
      · left; simpa [one,norm] using h
      · right; simpa [two] using h
    · rintro (h|h)
      · exact ⟨(vecEq h).symm,fun i hi => by rw [formula,formula,h i (by omega),h (i+1) hi]⟩
      · have rp := div_pos Opos Epos
        exact ⟨((vecEq h).trans ((conserve _ rp).2 (Or.inr rfl))).symm,fun i hi => by
          calc
            loss x i = loss (norm (O/E)) i := (equip _ rp i).symm
            _ = loss y i := by rw [formula,formula,h i (by omega),h (i+1) hi]⟩
  refine ⟨classify,?_⟩; intro d both
  obtain ⟨r,rp,h⟩ := propagate d; have a := d.2 0 (by omega); have b := d.2 1 (by omega)
  rw [formula,formula] at a b; have cross : y 0*y 2=x 0*x 2 := by
    dsimp [triple,work] at both; norm_num at a b; linear_combination -both+a+b
  rw [h 0 (by omega),h 2 (by omega)] at cross; norm_num [norm] at cross
  have one : r=1 := by
    have z : (r*r-1)*(x 0*x 2)=0 := by linear_combination cross
    have := (mul_eq_zero.mp z).resolve_right
      (mul_ne_zero (xp _ (by omega)).ne' (xp _ (by omega)).ne')
    nlinarith
  simpa [one,norm] using h

end GapLoss
