/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Renewal tail rigidity under asymmetric inspection rounding

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independence when analyzing sums of observations. The
recurrence from rounded inspection data is local.
-/

@[expose] public section

namespace MathlibExt.Probability.CrossResolutionInspectionTail
open Finset Filter Topology

private def block (k : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ i∈range k,f (n+i)

/-- **Stationary age and residual mass in a pair of unequal inspection bins.**
Let $p_n$ be the mass of a renewal gap of length $n+1$. Each feasible pair of exact
age and residual counts summing to $n$ contributes that same mass before normalization.
Bin the age by width $d$ and the residual by width $d+1$. The cell starting at age $i d$
and residual $j(d+1)$ has the following unnormalized mass. Dividing by the mean gap
length, when it is positive and finite, supplies the joint probability table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies independent observations. The binned stationary
renewal table is constructed here. -/
def cell (d : ℕ) (p : ℕ → ℝ) (i j : ℕ) :=
  ∑ x∈range d,∑ y∈range (d+1),p (i*d+j*(d+1)+x+y)

private theorem cell_eq (d) (p : ℕ → ℝ) (i j) :
    cell d p i j=block d (block (d+1) p) (i*d+j*(d+1)) := rfl

private theorem vanish (k C : ℕ) (pos : 0 < k) (f : ℕ → ℝ) (decay : Tendsto f atTop (𝓝 0))
    (zero : ∀ n, C ≤ n → block k f n = 0) : ∀ n, C ≤ n → f n = 0 := by
  intro n hn
  have period (t) (ht : C≤t) : f (t+k)=f t := by
    have h := sum_range_succ' (fun i ↦ f (t+i)) k
    rw [sum_range_succ] at h
    have next : (∑ x∈range k,f (t+(x+1)))=0 := by
      simpa [block,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using zero (t+1) (by omega)
    change (block k f t)+f (t+k)=_ at h; rw [zero t ht,next] at h; simpa using h
  have const (j : ℕ) : f (n+j*k)=f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,←Nat.add_assoc,period _ (by omega),ih]
  have hi : StrictMono (fun j : ℕ ↦ n+j*k) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp [Nat.succ_mul,pos]
  have tend := decay.comp hi.tendsto_atTop
  have h : (fun j : ℕ ↦ f (n+j*k))=fun _ ↦ f n := funext const
  change Tendsto (fun j : ℕ ↦ f (n+j*k)) atTop (𝓝 0) at tend; rw [h] at tend
  exact tendsto_nhds_unique tendsto_const_nhds tend

private theorem decay_block (k : ℕ) (f : ℕ → ℝ) (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (block k f) atTop (𝓝 0) := by
  have each (i : ℕ) : Tendsto (fun n ↦ f (n+i)) atTop (𝓝 0) := h.comp (tendsto_add_atTop_nat i)
  change Tendsto (fun n ↦ ∑ i∈range k,f (n+i)) atTop (𝓝 0)
  simpa using tendsto_finsetSum (a:=fun _ : ℕ ↦ (0:ℝ)) (range k) (fun i _ ↦ each i)

/-- **Independent unequal-width inspection bins force a delayed geometric recurrence.**
The observer sees only stationary age bins of width $d≥2$ and residual bins of width
$d+1$. Assume their joint table factors, expressed by the first-row and first-column
cross identities, with nonzero initial cell. Let $M=d(d+1)$. From index $d(d-1)$ on,
advancing the gap mass by $M$ multiplies it by a single factor read from the table.
No independence of the exact age and residual, or even of either unbinned coordinate,
is assumed. The algebra permits any real mass sequence tending to zero; it need not
be normalized. No recurrence is claimed below the stated starting index.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses independent observations. The tail restriction
imposed by two mismatched inspection resolutions is proved here. -/
theorem tail (d : ℕ) (hd : 2 ≤ d) (p : ℕ → ℝ) (decay : Tendsto p atTop (𝓝 0))
    (nz : cell d p 0 0 ≠ 0) (ind : ∀ i j, cell d p i j * cell d p 0 0 = cell d p i 0 * cell d p
        0 j) :
    ∀ n,d*(d-1) ≤ n → p (n+d*(d+1))=cell d p 0 d / cell d p 0 0 * p n := by
  let M := d*(d+1); let H := block d (block (d+1) p); let r := H M/H 0
  have base : H 0≠0 := by simpa [H,cell_eq] using nz
  have eq (a b : ℕ) : H (a*d+b*(d+1))*H 0=H (a*d)*H (b*(d+1)) := by simpa [H,cell_eq] using ind a b
  let C := d*(d-1)
  have move (n : ℕ) (hn : C≤n) : H (n+M)=r*H n := by
    let j := n%d; let i := n/d-j
    have low : d-1≤n/d := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [C,Nat.mul_comm] using hn)
    have sm : j≤n/d := by have h := Nat.mod_lt n (show 0<d by omega); dsimp [j]; omega
    have rep : i*d+j*(d+1)=n := by
      rw [Nat.mul_add,Nat.mul_one,←Nat.add_assoc,←Nat.add_mul,show i+j=n/d from
          Nat.sub_add_cancel sm]
      simpa [j,Nat.mul_comm] using Nat.div_add_mod n d
    have p1 := eq (i+(d+1)) j; have p2 := eq i d; have p3 := eq i j
    have v1 : (i+(d+1))*d+j*(d+1)=n+M := by rw [←rep]; dsimp [M]; ring
    have v2 : (i+(d+1))*d=i*d+M := by dsimp [M]; ring
    rw [v1,v2] at p1; rw [rep] at p3; change H (i*d+M)*H 0=_ at p2
    dsimp [r]; field_simp; apply mul_right_cancel₀ base
    linear_combination H 0*p1+H (j*(d+1))*p2-H M*p3
  let diff := fun n ↦ p (n+M)-r*p n
  have tending : Tendsto diff atTop (𝓝 0) := by
    simpa [diff] using (decay.comp (tendsto_add_atTop_nat M)).sub (decay.const_mul r)
  have zero (n) (hn : C≤n) : block d (block (d+1) diff) n=0 := by
    have switch (t k) : block k diff t=block k p (t+M)-r*block k p t := by
      simp [block,diff,sum_sub_distrib,mul_sum,Nat.add_right_comm]
    dsimp only [block]
    simp only [show ∀ t,(∑ i∈range (d+1),diff (t+i))=block (d+1) diff t from fun _ ↦
        rfl,switch,sum_sub_distrib,←mul_sum]
    change (∑ i∈range d,block (d+1) p (n+i+M))-r*H n=0
    simpa only [H,block,Nat.add_right_comm n M] using sub_eq_zero.mpr (move n hn)
  have mid := vanish d C (by omega) _ (decay_block _ _ tending) zero
  have last := vanish (d+1) C (by omega) _ tending mid
  intro n hn; have v := sub_eq_zero.mp (last n hn); simpa [diff,r,M,H,cell_eq] using v

end MathlibExt.Probability.CrossResolutionInspectionTail
