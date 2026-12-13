/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem kink (k N d : ℕ) (hk : k ≤ N) (hd : 0 < d) :
    let cells := fun u => min (N-k) (k-u)
    (cells (d-1):ℤ)-2*(cells d:ℤ)+(cells (d+1):ℤ)=
      (if k=d then 1 else 0)-(if 2*k=N+d then 1 else 0) := by
  dsimp only; split_ifs <;> omega

/-- **One negative displacement kink forces alternate possible totals in a two-bag split.**
A stock of $N$ tickets splits into two positive bags; the first size $k$ ranges from one
to $2m$ and the second is $N-k$. Independently sample a uniform zero-based position in each
bag. Keep the histogram of first minus second at nonnegative displacements, up to common
positive scale. At positive displacement $d$ read its second difference, the left neighbor
plus the right neighbor minus twice the bin. Suppose $m$ is a positive integer and the
known total budget is $3m\le N\le4m$. Prescribe second differences, in common units, of
minus one half at one and one at every other $d\le2m$. A strictly positive law on all
allowed splits fits exactly for odd $N$. The split weights below absorb the factors
$1/(k(N-k))$ and the common scale; any strictly positive weights normalize to a physical
law after multiplying back by the two bag sizes. Beyond the last possible bin the curve
is zero, so these differences determine the whole nonnegative histogram in those units.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The alternating-total construction for split displacements is derived here. -/
theorem split_position_alternating_totals (m N : ℕ) (hm : 0 < m) (lo : 3 * m ≤ N) (hi : N ≤ 4 * m) :
    let S := Icc 1 (2*m)
    let cells := fun (k d : ℕ) => ((min (N-k) (k-d) : ℕ) : ℝ)
    let read := fun (w : ℕ → ℝ) d => ∑ k ∈ S,w k*cells k d
    let target := fun d : ℕ => if d=1 then -(1:ℝ)/2 else 1
    (∃ w : ℕ → ℝ,(∀ k∈S,0<w k) ∧ ∀ d∈S,
      read w (d-1)-2*read w d+read w (d+1)=target d) ↔ N%2=1 := by
  classical
  intro S cells read target
  let link := fun d : ℕ => (N+d)%2=0 ∧ N+d≤4*m
  let parent := fun d : ℕ => (N+d)/2
  have formula w d (mem : d∈S) : read w (d-1)-2*read w d+read w (d+1)=
      w d-(if link d then w (parent d) else 0) := by
    obtain ⟨low,high⟩ := mem_Icc.mp mem
    have h k (hk : k∈S) : cells k (d-1)-2*cells k d+cells k (d+1)=
        (if k=d then (1:ℝ) else 0)-(if 2*k=N+d then 1 else 0) := by
      have ku := (mem_Icc.mp hk).2; have e := kink k N d (by omega) (by omega)
      dsimp only at e; dsimp only [cells]; split_ifs at e ⊢ <;> first | omega | exact_mod_cast e
    have fold : read w (d-1)-2*read w d+read w (d+1)=
        ∑ k ∈ S,((if k=d then w k else 0)-(if 2*k=N+d then w k else 0)) := by
      dsimp only [read]; rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]; apply sum_congr rfl
      intro k hk; have eq := h k hk; split_ifs at eq ⊢ <;> linear_combination w k*eq
    rw [fold,sum_sub_distrib]; simp only [sum_ite_eq',mem,ite_true]
    by_cases z : link d
    · have facts := z; change (N+d)%2=0 ∧ N+d≤4*m at facts
      have pin : parent d ∈ S := by apply mem_Icc.mpr; dsimp only [parent]; omega
      rw [ite_eq_left_iff.mpr (fun no => (no z).elim),sum_eq_single (parent d)]
      · have good : 2*parent d=N+d := by dsimp only [parent]; omega
        simp [good]
      · intro k _ ne; have bad : 2*k≠N+d := by dsimp only [parent] at ne; omega
        simp [bad]
      · exact fun no => (no pin).elim
    · have vanish k (hk : k∈S) : 2*k≠N+d := by
        have h := (mem_Icc.mp hk).2; change ¬((N+d)%2=0 ∧ N+d≤4*m) at z; omega
      rw [ite_eq_right_iff.mpr (fun yes => (z yes).elim),
        sum_eq_zero (fun k hk => by simp [vanish k hk])]
  constructor
  · rintro ⟨w,p,all⟩; by_contra! even
    have one : 1∈S := mem_Icc.mpr ⟨le_rfl,by omega⟩
    have no : ¬link 1 := by dsimp only [link]; omega
    have e := all 1 one; rw [formula _ _ one] at e
    simp only [target,no,ite_false,ite_true,sub_zero] at e
    linarith only [e,p 1 one]
  · intro odd; let w := fun d => target d+(if link d then 1 else 0)
    have one : link 1 := by dsimp only [link]; omega
    refine ⟨w,?_,?_⟩
    · intro k _; by_cases k1 : k=1
      · subst k; norm_num [w,target,one]
      · dsimp only [w,target]; split_ifs <;> norm_num at *
    · intro d hd; rw [formula _ _ hd]; by_cases z : link d
      · have dl := (mem_Icc.mp hd).1; have du := (mem_Icc.mp hd).2
        have f := z; change (N+d)%2=0 ∧ N+d≤4*m at f
        have pn : parent d≠1 := by dsimp only [parent]; omega
        have out : ¬link (parent d) := by dsimp only [link,parent]; omega
        simp [w,z,out,target,pn]
      · simp [w,z]

end MathlibExt.Probability
