/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private def bits {n : ℕ} (T : Finset (Fin n)) : BoolCube n := fun i => decide (i ∉ T)

private lemma cancel {n : ℕ} (S R : Finset (Fin n)) (outside : ¬ S ⊆ R) :
    ∑ T ∈ S.powerset, (-1:ℝ)^T.card * cubeChi n R (bits T) = 0 := by
  classical
  have ch (T : Finset (Fin n)) : cubeChi n R (bits T) = ∏ i ∈ T, if i ∈ R then (-1:ℝ) else 1 := by
    have val i : cubeVal (bits T i) = if i ∈ T then -1 else 1 := by
      by_cases h : i ∈ T <;> simp [bits,h]
    simp only [cubeChi,val,prod_ite_mem,prod_const,inter_comm R T]
  let t (i : Fin n) : ℝ := if i ∈ R then 1 else -1
  have term T : (-1:ℝ)^T.card * cubeChi n R (bits T) = ∏ i ∈ T, t i := by
    rw [ch, ← prod_const, ← prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases h : i ∈ R <;> simp [h,t]
  simp_rw [term]; rw [← prod_add_one]; obtain ⟨i,hi,h⟩ := not_subset.mp outside
  exact prod_eq_zero hi (by simp [t,h])

/-- **Binary degree cannot exceed real degree.** Let $f$ be a Boolean function on $n$ bits.
Use signs $+1$ for true and $-1$ for false. Assume its real expansion in products of input
signs has no nonzero coefficient involving more than $d$ positions. Then each binary
squarefree monomial on more than $d$ positions has coefficient zero. For a set $S$, its
binary coefficient is the parity of the number of true answers on inputs whose negative
positions form a subset of $S$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.2, Propositions 6.21 and 6.23, pp. 149–150. The propositions state
binary interpolation and the degree comparison. The true-positive sign encoding used here is
proved to give this version of the comparison. -/
theorem binary_degree_le_real_degree {n d : ℕ} (f : BoolCube n → Bool)
    (degree : MultilinearDegreeLE n (fun x => cubeVal (f x)) d) :
    ∀ S : Finset (Fin n), d < S.card →
      (∑ T ∈ S.powerset, if f (fun i => decide (i ∉ T)) then (1 : ZMod 2) else 0) = 0 := by
  classical
  intro S hs
  let F x := cubeVal (f x)
  let c := boolFourierCoeff n F
  have alt : (∑ T ∈ S.powerset, (-1:ℝ)^T.card * F (bits T)) = 0 := by
    conv_lhs => enter [2,T,2]; rw [← sum_boolFourierCoeff_mul_cubeChi F (bits T)]
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_eq_zero; intro R _
    by_cases sub : S ⊆ R
    · have z := degree R (hs.trans_le (card_le_card sub)); simp [F,z]
    · have e T : (-1:ℝ)^T.card * (c R * cubeChi n R (bits T)) =
          c R * ((-1:ℝ)^T.card * cubeChi n R (bits T)) := by ring
      change (∑ T ∈ S.powerset, (-1:ℝ)^T.card * (c R * cubeChi n R (bits T))) = _
      simp_rw [e]; rw [← mul_sum,cancel S R sub,mul_zero]
  have base := cancel S ∅ (by
    simpa using (nonempty_iff_ne_empty.mp (card_pos.mp (by omega : 0 < S.card))))
  simp only [cubeChi_empty,mul_one] at base
  have eq T : (-1:ℝ)^T.card * (if f (bits T) then 1 else 0) =
      ((-1:ℝ)^T.card * F (bits T) + (-1:ℝ)^T.card)/2 := by
    cases h : f (bits T) <;> simp [F,h]
  have zr : (∑ T ∈ S.powerset, (-1:ℝ)^T.card * (if f (bits T) then 1 else 0)) = 0 := by
    simp_rw [eq]; rw [← Finset.sum_div,sum_add_distrib,alt,base]; norm_num
  have zi : (∑ T ∈ S.powerset, (-1:ℤ)^T.card * (if f (bits T) then 1 else 0)) = 0 := by
    exact_mod_cast zr
  have mod := congrArg (Int.castRingHom (ZMod 2)) zi
  simp only [map_sum,map_mul,map_pow,map_neg,map_one,map_zero,apply_ite] at mod
  change (∑ T ∈ S.powerset, if f (bits T) then (1 : ZMod 2) else 0) = 0
  simpa [show (-1 : ZMod 2) = 1 by decide] using mod

/-- **Exact recovery from low-weight membership queries.** Let $f$ and $g$ be Boolean tables
on $n$ input bits. Encode each output by $+1$ for true and $-1$ for false. Suppose that in
both sign expansions as sums of coordinate products every nonzero term uses at most $d$
coordinates. If the two tables agree at all inputs with at most $d$ negative coordinates,
they are identical. Thus this fixed set of membership queries distinguishes all possible
targets of the stated degree, without any random sampling assumption.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.2, Propositions 6.21 and 6.23, pp. 149–150, for the interpolation
formula and the degree comparison; the identification by low-weight queries is proved here,
and no reconstruction time bound is asserted. -/
theorem low_weight_queries_determine {n d : ℕ} (f g : BoolCube n → Bool)
    (df : MultilinearDegreeLE n (fun x => cubeVal (f x)) d)
    (dg : MultilinearDegreeLE n (fun x => cubeVal (g x)) d)
    (answers : ∀ T : Finset (Fin n), T.card ≤ d →
      f (fun i => decide (i ∉ T)) = g (fun i => decide (i ∉ T))) : f = g := by
  classical
  let v (h : BoolCube n → Bool) (T : Finset (Fin n)) : ZMod 2 := if h (bits T) then 1 else 0
  have same (T : Finset (Fin n)) : v f T = v g T := by
    induction T using Finset.strongInductionOn
    rename_i T ih
    by_cases lo : T.card ≤ d
    · exact congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0) (answers T lo)
    · have zf := binary_degree_le_real_degree f df T (lt_of_not_ge lo)
      have zg := binary_degree_le_real_degree g dg T (lt_of_not_ge lo)
      have eq : (∑ U ∈ T.powerset, v f U) = ∑ U ∈ T.powerset, v g U := zf.trans zg.symm
      rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : T ⊆ T)),
        ← sum_erase_add T.powerset (v g) (mem_powerset.mpr (Subset.rfl : T ⊆ T))] at eq
      have rest : (∑ U ∈ T.powerset.erase T, v f U) = ∑ U ∈ T.powerset.erase T, v g U :=
        sum_congr rfl fun U hU => ih _ (Finset.ssubset_iff_subset_ne.mpr
          ⟨mem_powerset.mp (mem_erase.mp hU).2,(mem_erase.mp hU).1⟩)
      exact add_left_cancel (rest ▸ eq)
  funext x; let T := univ.filter fun i => x i = false
  have point : bits T = x := by funext i; cases e : x i <;> simp [bits,T,e]
  have eq := same T; simp only [v,point] at eq
  cases a : f x <;> cases b : g x <;> first | rfl | simp [a,b] at eq

end BooleanCube
