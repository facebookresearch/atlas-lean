/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Return counts in a randomly signed two-sheet lift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walks on graphs, pp. 35–36; §3.5.1, parity labels, pp. 62–63. Vadhan uses parity tests of
independent bits and studies graph walks. This trace calculation weights a supplied family of
closed base walks; repeated edge occurrences use the same sign.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RandomLiftReturnFluctuations
open Finset
variable {E W : Type*} [Fintype E] [DecidableEq E] [Fintype W]

/-- **Sheet sign of an odd-edge support.** Use one sign bit per edge label, even if
the walk traverses that edge repeatedly or backwards: the bit `true` contributes $-1$ (switch
sheets) and `false` contributes $+1$ (stay). The sign of a support is the product over its
labels, so a label used an even number of times drops out. The empty support always has sign
one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walks on graphs, pp. 35–36; §3.5.1, Construction 3.18 and Proposition 3.19, pp. 62–63.
Vadhan constructs XOR bits of independent bits, proves their pairwise independence, and
discusses walks on graphs. The sign encoding of edge bits and the two-sheet lift calculation are
introduced here. -/
def sign (u : Finset E) (s : E → Bool) : ℝ := ∏ e ∈ u,if s e then (-1:ℝ) else 1

private theorem ortho (u v : Finset E) :
    (∑ s : E → Bool,sign u s*sign v s)=if u=v then (Fintype.card (E → Bool):ℝ) else 0 := by
  classical
  let h := fun (T : Finset E) e (b : Bool) ↦ if e ∈ T then (if b then (-1:ℝ) else 1) else 1
  have expand T (s : E → Bool) : sign T s=∏ e,h T e (s e) := by
    simp only [h,sign,← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [expand,← prod_mul_distrib]; rw [← Fintype.prod_sum (fun e b ↦ h u e b*h v e b)]
  by_cases eq : u=v
  · subst v; simp only [ite_true]; have row e : (∑ b,h u e b*h u e b)=2 := by
      by_cases m : e ∈ u <;> norm_num [h,m,Fintype.sum_bool]
    simp_rw [row]; simp [Fintype.card_pi]
  · rw [ite_eq_right eq]; obtain ⟨e,ne⟩ : ∃ e,¬(e ∈ u ↔ e ∈ v) := by
      by_contra! all; exact eq (ext all)
    exact prod_eq_zero (mem_univ e) (by by_cases l : e ∈ u <;> by_cases r : e ∈ v <;>
      simp_all [h])

/-- **Mean and variance of weighted closed lifts.** For a finite family of closed base walks
over a finite set of edge labels, supply for each walk its odd-edge support and a real weight.
Starting in either sheet returns to the same sheet exactly if the product sign is positive, so its
number of closed lifts is one plus that sign. With uniformly sampled edge signs the empty supports
always lift twice. Each nonempty support instead contributes its weight once to the mean. The
variance sums the squares of the total weights in the nonempty support classes. It vanishes iff all
such class totals vanish: with signed weights this allows cancellation between different walks. The
moments below are multiplied by the number of sign assignments to avoid a division.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walks on graphs, pp. 35–36; §3.5.1, parity labels, pp. 62–63. The source uses parity
labels and finite walks. Here the variance groups walks by identical nonempty support: after
centring, the cross term of two walks survives only when their supports are equal and nonempty.
-/
theorem trace (odd : W → Finset E) (w : W → ℝ) :
    let H : ℝ := Fintype.card (E → Bool)
    let G := fun T : Finset E ↦ ∑ j,if odd j=T then w j else 0
    let μ := (∑ j,w j)+G ∅
    let X := fun s ↦ ∑ j,w j*(1+sign (odd j) s)
    (∑ s,X s)=H*μ ∧ (∑ s,(X s-μ)^2)=H*(∑ T : Finset E,if T=∅ then 0 else (G T)^2) ∧
      ((∀ s,X s=μ) ↔ ∀ T,T ≠ ∅ → G T=0) := by
  classical
  intro H G μ X
  have single (T : Finset E) : (∑ s : E → Bool,sign T s)=if T=∅ then H else 0 := by
    simpa [sign,H] using ortho T ∅
  have expansion s : X s-μ=∑ T : Finset E,(if T=∅ then 0 else G T)*sign T s := by
    have grp : (∑ j,w j*sign (odd j) s)=∑ T : Finset E,G T*sign T s := by
      dsimp [G]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro j _
      simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    have split (T : Finset E) : G T*sign T s=(if T=∅ then G ∅ else 0)+
        (if T=∅ then 0 else G T)*sign T s := by by_cases e : T=∅ <;> simp [e,sign]
    dsimp only [X,μ]; simp_rw [mul_add,mul_one,sum_add_distrib,grp]
    rw [sum_congr rfl (fun T _ ↦ split T),sum_add_distrib]; simp
  let c := fun T : Finset E ↦ if T=∅ then 0 else G T
  have mean0 : (∑ s : E → Bool,(X s-μ))=0 := by
    rw [sum_congr rfl fun s _ ↦ expansion s,sum_comm]; apply sum_eq_zero; intro T _
    rw [← mul_sum,single]; split_ifs <;> ring
  have second : (∑ s : E → Bool,(X s-μ)^2)=H*(∑ T : Finset E,(c T)^2) := by
    have term s : (X s-μ)^2=∑ T,∑ U,c T*c U*(sign T s*sign U s) := by
      rw [expansion,sq,sum_mul]; apply sum_congr rfl; intro T _; rw [mul_sum]
      apply sum_congr rfl; intro U _; dsimp [c]; ring
    simp_rw [term]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro T _; rw [sum_comm]
    simp_rw [← mul_sum,ortho]; simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,H]; ring
  have shape T : (c T)^2=(if T=∅ then 0 else (G T)^2) := by by_cases eq : T=∅ <;> simp [c,eq]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at mean0
  refine ⟨by dsimp [H]; linarith,by simpa only [shape] using second,⟨?_,?_⟩⟩
  · intro all T ne; have h : (∑ U : Finset E,(c U)^2)=0 := by
      simp [all] at second; exact second.resolve_left (by dsimp [H]; positivity)
    have z := (sum_eq_zero_iff_of_nonneg (fun U _ ↦ sq_nonneg (c U))).mp h T (mem_univ _)
    simpa [c,ne] using sq_eq_zero_iff.mp z
  · intro flat s; have z T : c T=0 := by by_cases eq : T=∅ <;> simp [c,eq,flat]
    apply sub_eq_zero.mp; rw [expansion]; change (∑ T,c T*sign T s)=0; simp [z]

end MathlibExt.Combinatorics.RandomLiftReturnFluctuations
