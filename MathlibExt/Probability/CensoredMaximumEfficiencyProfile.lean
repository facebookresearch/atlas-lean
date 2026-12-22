/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Biased reporting of one- and two-draw maxima

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite independent sampling, pp. 24–25. Vadhan uses independent draws to sample finite
populations. The two censored maximum reports and their inversion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CensoredMaximumEfficiencyProfile
open Finset

/-- **Alternating reconstruction of scaled cumulative masses.** The input sequence
contains, up to one common factor, the sum of the cumulative masses immediately before and
after each named label. Start with the empty prefix mass zero and run the recurrence in order.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite independent sampling, pp. 24–25. Vadhan studies independent samples. The
alternating prefix calibration for censored maximum histograms is defined here. -/
def accumulate (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => r i-accumulate r i

/-- **Single and double maxima identify an ordered law under unknown reporting bias.**
For a finite chain of labels assume strictly positive source masses and reporting efficiencies,
normalization of the source and positive retained fractions in both experiments. The second
measurement uses two independent draws and reports their maximum, with the same acceptance
chance per winning label as in the one-draw measurement. From the separately normalized
histograms the accumulated ratios recover all source masses and efficiency ratios. One
histogram alone can arise from distinct positive two-label source laws and efficiencies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite independent sampling, pp. 24–25. Vadhan uses independent draws for finite
sampling. The label-dependent censoring model and maximum-profile inverse are proved here. -/
theorem recover (n : ℕ) (p e U V : ℕ → ℝ) (pp : ∀ i, i < n → 0 < p i)
    (pe : ∀ i, i < n → 0 < e i) (norm : (∑ i ∈ range n, p i) = 1)
    (A B : ℝ) (pa : 0 < A) (pb : 0 < B) :
    let F := fun i ↦ ∑ j ∈ range i,p j
    (∀ i,i<n → U i=e i*p i/A ∧ V i=e i*((F (i+1))^2-(F i)^2)/B) →
      let r := fun i ↦ V i/U i; let K := accumulate r
      let P := fun i ↦ (K (i+1)-K i)/K n
      (∀ i,i ≤ n → K i=A/B*F i) ∧ (∀ i,i<n → P i=p i) ∧
        (∀ i j,i<n → j<n → (U i/P i)/(U j/P j)=e i/e j) ∧
        ((1/4:ℝ)*(2/3)/((1/4)*(2/3)+(3/4)*(2/9))=(1/2)*(1/2)/((1/2)*(1/2)+(1/2)*(1/2))) := by
  intro F obs r K P
  have succF i : F (i+1)=F i+p i := sum_range_succ ..
  have ratio i (hi : i<n) : r i=(A/B)*(F (i+1)+F i) := by
    obtain ⟨u,v⟩ := obs i hi; dsimp only [r]; rw [u,v,succF]
    field_simp [pa.ne',pb.ne',(pp i hi).ne',(pe i hi).ne']; ring
  have acc i (hi : i ≤ n) : K i=A/B*F i := by
    induction i with
    | zero => simp [K,accumulate,F]
    | succ i ih => change r i-K i=_; rw [ratio i (by omega),ih (by omega)]; ring
  have last : K n=A/B := by rw [acc n le_rfl,show F n=1 from norm,mul_one]
  have atom i (hi : i<n) : P i=p i := by
    dsimp only [P]; rw [acc _ (by omega),acc i hi.le,last,succF]; field_simp [pa.ne',pb.ne']; ring
  refine ⟨acc,atom,?_,by norm_num⟩
  intro i j hi hj; rw [atom i hi,atom j hj,(obs i hi).1,(obs j hj).1]
  field_simp [pa.ne',(pp i hi).ne',(pp j hj).ne',(pe j hj).ne']

end MathlibExt.Probability.CensoredMaximumEfficiencyProfile
