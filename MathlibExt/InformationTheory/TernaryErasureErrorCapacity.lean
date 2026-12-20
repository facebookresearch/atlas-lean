/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real Finset

private lemma splitN (r u : ℝ) :
    negMulLog (r*u) + negMulLog (r*(1-u)) = negMulLog r + r * binEntropy u := by
  rw [negMulLog_mul, negMulLog_mul,binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring

/-- **Capacity and all maximizing inputs of the binary erasure-error channel.**
Each transmitted bit is erased with probability $d$, flipped with probability $d$, and
returned intact with probability $1-2d$, for $0\le d\le1/2$. Let $h$ denote binary entropy
in nats. Its maximum single-use mutual information is
$(1-d)[\log2-h(d/(1-d))]$. The fair input attains it. It is the only maximizing input
unless $d=1/3$, when the output law does not depend on the input and every input is optimal.
The information is evaluated as output entropy minus mean row entropy for the three outputs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise IV.14, p. 464, asks for the capacity of the displayed erasure-error
channel. Section 19.4 (pp. 382–383) of the same book shows that a capacity-achieving input
of a channel with a symmetry group acting transitively on its inputs, as this one has, can be
taken uniform; Corollary 5.5 (p. 94) shows that the capacity-achieving output distribution is
unique, which gives the uniqueness of the maximizing input when $d\ne1/3$. The closed-form
value in nats is derived here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ternary_erasure_error_capacity (d : ℝ) (hd : d ∈ Set.Icc 0 (1 / 2 : ℝ)) :
    let W := fun (x : Bool) (y : Option Bool) => match y with
      | none => d | some b => if x = b then 1-2*d else d
    let H := fun v : Option Bool → ℝ => ∑ y, negMulLog (v y)
    let I := fun p : ℝ => H (fun y => (1-p)*W false y + p*W true y) -
      ((1-p)*H (W false) + p*H (W true))
    let C := (1-d) * (log 2 - binEntropy (d/(1-d)))
    I (1/2) = C ∧ IsGreatest (I '' Set.Icc (0:ℝ) 1) C ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, I p = C ↔ d = 1/3 ∨ p = 1/2 := by
  intro W H I C
  let r := 1-d
  have rp : 0 < r := by dsimp only [r]; linarith [hd.2]
  let θ := fun p : ℝ => (d+(1-3*d)*p)/r
  have scale (t : ℝ) : r*(t/r) = t := by field_simp [rp.ne']
  have hrow (x : Bool) : H (W x) = negMulLog d + negMulLog r + r*binEntropy (d/r) := by
    have e := splitN r (d/r); rw [scale, mul_sub, mul_one,scale] at e
    dsimp only [H]; rw [Fintype.sum_option,Fintype.sum_bool]
    have rsub : r-d = 1-2*d := by dsimp only [r]; ring
    rw [rsub] at e; cases x <;> simp [W] <;> linarith only [e]
  have calcI (p : ℝ) : I p = r*(binEntropy (θ p) - binEntropy (d/r)) := by
    let v := fun y => (1-p)*W false y + p*W true y
    have a : v none = d := by dsimp [v,W]; ring
    have b : v (some true) = r*θ p := by dsimp [v,W,θ]; rw [scale]; ring
    have c : v (some false) = r*(1-θ p) := by
      dsimp only [v,W,θ]; rw [mul_sub r,scale]; dsimp only [r]; simp; ring
    change H v - ((1-p)*H (W false)+p*H (W true)) = _
    rw [hrow false,hrow true]
    simp only [H,Fintype.sum_option,Fintype.sum_bool,a,b,c,splitN]; ring
  have half : θ (1/2) = 2⁻¹ := by dsimp only [θ,r]; field_simp [show 1-d ≠ 0 from rp.ne']; ring
  have cap : I (1/2) = C := by rw [calcI,half,binEntropy_eq_log_two.mpr rfl]
  refine ⟨cap, ⟨⟨1/2,⟨by norm_num,by norm_num⟩,cap⟩,?_⟩,?_⟩
  · rintro _ ⟨p,_,rfl⟩; rw [calcI]; apply mul_le_mul_of_nonneg_left _ rp.le
    exact sub_le_sub_right binEntropy_le_log_two _
  · intro p _; rw [calcI]; change r * _ = r * _ ↔ _
    rw [mul_right_inj' rp.ne', sub_left_inj, binEntropy_eq_log_two]
    have iff : θ p = 2⁻¹ ↔ (1-3*d)*(2*p-1)=0 := by
      dsimp only [θ]; rw [div_eq_iff rp.ne']; dsimp only [r]
      constructor <;> intro h <;> linarith only [h]
    rw [iff,mul_eq_zero]; constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

end InformationTheory
