/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Global orientation from perturbed fold and distance transforms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares distributions through event
probabilities. The noisy finite-probe inversion with one common orientation is local.
-/

@[expose] public section

namespace MathlibExt.Probability.NoisyMirrorGapOrientation
open Finset Polynomial

private noncomputable def cost (n : ℕ) (T : Finset ℝ) :=
  ∑ i∈T,∑ j∈range (n+1),|(Lagrange.basis T id i).coeff j|

private theorem bounded (n : ℕ) (Z T : Finset ℝ) (inside : T ⊆ Z) (many : n < T.card) (p : ℝ[X])
    (deg : p.natDegree ≤ n) (e : ℝ) (ne : 0 ≤ e) (small : ∀ x ∈ T, |p.eval x| ≤ e) (j : ℕ) (hj
        : j ≤ n) :
    |p.coeff j|≤(∑ U∈Z.powerset,cost n U)*e := by
  classical
  have h := Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p) (fun _ _ _ _ h ↦ h)
    (degree_le_natDegree.trans_lt (by exact_mod_cast (deg.trans_lt many)))
  have coeff := congrArg (fun g : ℝ[X] ↦ g.coeff j) h
  change p.coeff j=(∑ i∈T,C (p.eval i)*Lagrange.basis T id i).coeff j at coeff
  simp only [finsetSum_coeff,coeff_C_mul] at coeff; rw [coeff]
  apply (abs_sum_le_sum_abs ..).trans
  have one (i) (hi : i∈T) : |p.eval i*(Lagrange.basis T id i).coeff j| ≤
      (∑ k∈range (n+1),|(Lagrange.basis T id i).coeff k|)*e := by
    rw [abs_mul,mul_comm]
    apply mul_le_mul _ (small i hi) (abs_nonneg _) (sum_nonneg (fun _ _ ↦ abs_nonneg _))
    exact single_le_sum (f:=fun k : ℕ ↦ |(Lagrange.basis T id i).coeff k|) (fun _ _ ↦
        abs_nonneg _) (mem_range.mpr (by omega))
  apply (sum_le_sum one).trans; rw [←sum_mul]; apply mul_le_mul_of_nonneg_right _ ne
  exact single_le_sum (f:=cost n) (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦
      abs_nonneg _))) (mem_powerset.mpr inside)

/-- **Noisy folded and pair-gap surveys recover one common orientation with square-root error.**
For a law on integer sites zero through $n$, write $P$ for its mass polynomial and $R$
for its reversal on that interval. A folded single draw gives the transform $P+R$
(twice the transform after a fair orientation choice); independently differencing two
draws and shifting by $n$ gives $PR$. At more than $2n$ distinct settings, allow errors
$d,e$ in the two transforms. Every competing law is within $C\sqrt{d+e}$ per site of
the reference in one global orientation, direct or reversed. The constant depends on
the settings and length only. The algebra needs just a unit bound on the reference
transform, which a probability law satisfies at discounts in $[0,1]$. Positive total
error is assumed here; this is a stability statement, not an exact-data inverse.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares event probabilities of finite laws.
The global orientation bound for two perturbed polynomial surveys is local. -/
theorem stability (n : ℕ) (Z : Finset ℝ) (many : 2 * n < Z.card) :
    ∃ C : ℝ,0<C ∧ ∀ (P Q : ℝ[X]) (d e : ℝ), P.natDegree≤n → Q.natDegree≤n →
      0≤d → 0≤e → 0<d+e → (∀ z∈Z,|P.eval z|≤1) →
      (∀ z∈Z,|(P+reflect n P).eval z-(Q+reflect n Q).eval z|≤d) →
      (∀ z∈Z,|(P*reflect n P).eval z-(Q*reflect n Q).eval z|≤e) →
      (∀ j≤n,|P.coeff j-Q.coeff j|≤C*Real.sqrt (d+e)) ∨
        ∀ j≤n,|P.coeff j-(reflect n Q).coeff j|≤C*Real.sqrt (d+e) := by
  classical
  let B := ∑ U∈Z.powerset,cost n U
  have nn : 0≤B := sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ abs_nonneg _)))
  refine ⟨B+1,by linarith,?_⟩; intro P Q d e dp dq nd ne positive unit folded pairs
  let A := P-Q; let F := P-reflect n Q; let s := Real.sqrt (d+e)
  have dega : A.natDegree≤n := (natDegree_sub_le ..).trans (max_le dp dq)
  have revdeg : (reflect n Q).natDegree≤n := natDegree_reflect_le.trans (max_le le_rfl dq)
  have degf : F.natDegree≤n := (natDegree_sub_le ..).trans (max_le dp revdeg)
  have err (z) (hz : z∈Z) : |A.eval z|≤s ∨ |F.eval z|≤s := by
    let x := (P+reflect n P).eval z-(Q+reflect n Q).eval z
    let y := (P*reflect n P).eval z-(Q*reflect n Q).eval z
    have id : A.eval z*F.eval z=P.eval z*x-y := by
      dsimp [A,F,x,y]
      simp only [eval_sub,eval_add,eval_mul]
      ring
    have h : |A.eval z| * |F.eval z| ≤ d+e := by
      rw [←abs_mul,id]; apply (abs_sub ..).trans; rw [abs_mul]
      have fx : |x|≤d := folded z hz; have fy : |y|≤e := pairs z hz
      nlinarith only [mul_le_mul (unit z hz) fx (abs_nonneg _) zero_le_one,fy]
    by_contra! v; have b := mul_lt_mul_of_pos_right v.1 (show 0<s from Real.sqrt_pos.mpr positive)
    have c := mul_lt_mul_of_pos_left v.2 (show 0 < |A.eval z| from (Real.sqrt_pos.mpr
        positive).trans v.1)
    have sq : s^2=d+e := Real.sq_sqrt (add_nonneg nd ne); nlinarith only [b,c,h,sq]
  let T := Z.filter (fun z ↦ |A.eval z|≤s)
  have control (U : Finset ℝ) (f : ℝ[X]) (sub : U⊆Z) (card : n<U.card) (deg : f.natDegree≤n)
      (good : ∀ z∈U,|f.eval z|≤s) (j : ℕ) (hj : j≤n) : |f.coeff j|≤(B+1)*s := by
    have h := bounded n Z U sub card f deg s (Real.sqrt_nonneg _) good j hj
    change |f.coeff j|≤B*s at h; linarith only [h,Real.sqrt_nonneg (d+e)]
  by_cases m : n<T.card
  · left
    intro j hj
    simpa [A] using control T A (filter_subset _ _) m dega (fun _ h ↦ (mem_filter.mp h).2) j hj
  · let V := Z.filter (fun z ↦ ¬|A.eval z|≤s)
    have count := card_filter_add_card_filter_not (s:=Z) (fun z ↦ |A.eval z|≤s)
    change T.card+V.card=Z.card at count
    right
    intro j hj
    simpa [F] using control V F (filter_subset _ _) (show n<V.card by omega) degf (fun z h ↦
        (err z (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2) j hj

end MathlibExt.Probability.NoisyMirrorGapOrientation
