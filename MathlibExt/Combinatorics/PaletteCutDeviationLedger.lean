/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Local recoloring bounds for palette cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan independently colors vertices with
two colors and averages crossing edges. This deterministic local criterion permits more colors,
heterogeneous proposals and palette constraints.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PaletteCutDeviationLedger
open Finset
variable {V E K : Type*} [Fintype V] [Fintype E] [Fintype K] [DecidableEq V] [DecidableEq K]

/-- **Weighted multiway cut.** Vertices get colors, and a directed record of an edge
contributes its real weight only if its endpoints have different colors. An undirected edge
may simply be listed once, in either orientation. Loops are excluded in the subsequent sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The source uses two vertex sides for
MaxCut. This score permits any finite color alphabet. -/
noncomputable def score (a b : E → V) (w : E → ℝ) (c : V → K) :=
  ∑ e,if c (a e)=c (b e) then 0 else w e

/-- **One-vertex deviation.** Change just the indicated vertex to a proposed color and
subtract the original score. Zero-probability alternatives can be disallowed at any vertex;
retaining the current color always has zero gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan samples a whole cut and studies its
mean. The unilateral comparison here is measured at a supplied fixed coloring. -/
noncomputable def gain (a b : E → V) (w : E → ℝ) (c : V → K) (v : V) (k : K) :=
  score a b w (Function.update c v k)-score a b w c

/-- **Certificate from all admissible recolorings.** Give each vertex a normalized,
nonnegative proposal row supported on its allowed colors. The sum of expected one-vertex
gains is the sum of the two endpoint deviation values per edge minus twice its current
contribution. Thus local stability forces a lower bound on the current score depending on
the chance of proposing the opposite endpoint's current color. At equality every positive-
mass proposal is neutral. With $q$ equally likely colors at each vertex, this gives the
usual fraction $1-1/q$ of total weight for every locally stable coloring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. The book derives an expected half-cut via
independent fair bits. This finite palette inequality and equality test follow from individual
deviations, not from joint independent coloring. -/
theorem ledger (a b : E → V) (loopless : ∀ e, a e ≠ b e) (w : E → ℝ) (c : V → K)
    (p : V → K → ℝ) (pn : ∀ v k, 0 ≤ p v k) (norm : ∀ v, (∑ k, p v k) = 1) :
    let g := gain a b w c
    let quota := ∑ e,w e*(2-p (a e) (c (b e))-p (b e) (c (a e)))
    (∑ v,∑ k,p v k*g v k)=quota-2*score a b w c ∧
      ((∀ v k,0 < p v k → g v k ≤ 0) → quota ≤ 2*score a b w c ∧
        (quota=2*score a b w c ↔ ∀ v k,0 < p v k → g v k=0)) := by
  classical
  intro g quota
  let pay := fun (e : E) (x y : K) ↦ if x=y then 0 else w e
  have row u (j : K) e : (∑ k,p u k*pay e k j)=(1-p u j)*w e := by
    have term k : p u k*pay e k j=p u k*w e-(if k=j then p u j*w e else 0) := by
      by_cases eq : k=j <;> simp [pay,eq]
    simp_rw [term,sum_sub_distrib]; rw [← sum_mul,norm]; simp; ring
  have single (e : E) v k : pay e (Function.update c v k (a e)) (Function.update c v k (b e))-
      pay e (c (a e)) (c (b e)) =
      if v=a e then pay e k (c (b e))-pay e (c (a e)) (c (b e)) else if v=b e then
        pay e k (c (a e))-pay e (c (a e)) (c (b e)) else 0 := by
    by_cases h : v=a e
    · subst v; simp [Function.update,(loopless e).symm]
    · by_cases h' : v=b e
      · subst v; simp [Function.update,loopless e,pay,eq_comm]
      · simp [Function.update,h,h',Ne.symm h,Ne.symm h']
  have eq : (∑ v,∑ k,p v k*g v k)=quota-2*score a b w c := by
    have raw v k : g v k=∑ e,(pay e (Function.update c v k (a e)) (Function.update c v k (b e))-
        pay e (c (a e)) (c (b e))) := by unfold g gain score; rw [← sum_sub_distrib]
    simp_rw [raw,mul_sum]; rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset E))]; rw [sum_comm]
    dsimp only [quota,score]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro e _
    simp_rw [single,mul_ite,mul_zero]
    have h (k : K) : (∑ v : V,if v=a e then p v k*(pay e k (c (b e))-pay e (c (a e)) (c (b e)))
        else if v=b e then p v k*(pay e k (c (a e))-pay e (c (a e)) (c (b e))) else 0)=
        p (a e) k*(pay e k (c (b e))-pay e (c (a e)) (c (b e)))+
        p (b e) k*(pay e k (c (a e))-pay e (c (a e)) (c (b e))) := by
      have t v : (if v=a e then p v k*(pay e k (c (b e))-pay e (c (a e)) (c (b e)))
          else if v=b e then p v k*(pay e k (c (a e))-pay e (c (a e)) (c (b e))) else 0)=
        (if v=a e then p v k*(pay e k (c (b e))-pay e (c (a e)) (c (b e))) else 0)+
        (if v=b e then p v k*(pay e k (c (a e))-pay e (c (a e)) (c (b e))) else 0) := by
        by_cases h : v=a e
        · have h' : v ≠ b e := fun z ↦ loopless e (h.symm.trans z)
          simp only [ite_eq_left h,ite_eq_right h',add_zero]
        · simp only [ite_eq_right h,zero_add]
      simp_rw [t,sum_add_distrib]; simp
    simp_rw [h,sum_add_distrib,mul_sub,sum_sub_distrib,← sum_mul,row,norm]
    dsimp [pay]; split_ifs <;> ring
  refine ⟨eq,?_⟩; intro stable
  have non v k : p v k*g v k ≤ 0 := by
    by_cases z : p v k=0; · simp [z]
    exact mul_nonpos_of_nonneg_of_nonpos (pn v k) (stable v k (lt_of_le_of_ne (pn v k) (Ne.symm z)))
  have le : (∑ v,∑ k,p v k*g v k) ≤ 0 := sum_nonpos fun v _ ↦ sum_nonpos fun k _ ↦ non v k
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro z v k pos; rw [z,sub_self] at eq
    have inner := (sum_eq_zero_iff_of_nonpos (fun v _ ↦ sum_nonpos (fun k _ ↦ non v k))).mp
      eq v (mem_univ _)
    have hit := (sum_eq_zero_iff_of_nonpos (fun k _ ↦ non v k)).mp inner k (mem_univ _)
    exact (mul_eq_zero.mp hit).resolve_left pos.ne'
  · intro flat; have z : (∑ v,∑ k,p v k*g v k)=0 := by
      apply sum_eq_zero; intro v _; apply sum_eq_zero; intro k _; by_cases zero : p v k=0
      · simp [zero]
      · rw [flat v k (lt_of_le_of_ne (pn v k) (Ne.symm zero)),mul_zero]
    linarith

end MathlibExt.Combinatorics.PaletteCutDeviationLedger
