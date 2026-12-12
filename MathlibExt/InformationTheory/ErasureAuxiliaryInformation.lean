/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.SymmetricChannelCapacity

namespace InformationTheory

open scoped ENNReal

private theorem scaledEntropy {A : Type*} [Fintype A] (r : PMF A) (c : ℝ≥0∞) :
    (∑ a, Real.negMulLog (c * r a).toReal) = Real.negMulLog c.toReal +
      c.toReal * (shannonEntropy r * Real.log 2) := by
  have hr : ∑ a, (r a).toReal = 1 := by
    have h : ∑ a, r a = 1 := by simpa only [tsum_fintype] using r.tsum_coe
    rw [← ENNReal.toReal_sum (fun a _ => r.apply_ne_top a), h]; simp
  rw [shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  simp only [ENNReal.toReal_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hr, one_mul]

/-- **Information retained after independent erasure.** Let $(U,X)$ have any joint law on
finite alphabets. Independently erase $X$ with probability $e$, using a fresh output symbol
for erasure. If $Y$ is the output, then $I(U;Y)=(1-e)I(U;X)$, including at $e=0$ and $e=1$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of 16 August 2024,
§33.4, Example 33.6, p. 639, the displayed identity specialized to finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erasure_auxiliary_information {U X : Type*} [Finite U] [Fintype X] [DecidableEq X]
    (p : PMF (U × X)) (e : ℝ≥0∞) (he : e ≤ 1) :
    finiteMutualInformation (p.bind fun t => (erasureChannel e he t.2).map (Prod.mk t.1)) =
      (1 - e.toReal) * finiteMutualInformation p := by
  classical
  letI := Fintype.ofFinite U
  let q := p.bind fun t => (erasureChannel e he t.2).map (Prod.mk t.1)
  let r := 1 - e
  have hatom (u : U) (y : Option X) : q (u, y) = ∑ x, p (u,x) * erasureChannel e he x y := by
    have hm (u' : U) (x : X) : ((erasureChannel e he x).map (Prod.mk u')) (u,y) =
        if u = u' then erasureChannel e he x y else 0 := by
      rw [PMF.map_apply, tsum_eq_single y]
      · simp
      · intro o ho
        simp [Ne.symm ho]
    rw [show q (u,y) = _ from PMF.bind_apply _ _ _, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [hm, mul_ite, mul_zero]
    simp [Finset.sum_ite_eq]
  have h0 (u : U) : q (u,none) = e * (p.map Prod.fst) u := by
    rw [hatom, PMF.map_fst_apply]
    simp only [erasureChannel_none, ← Finset.sum_mul]
    exact mul_comm _ _
  have h1 (u : U) (x : X) : q (u,some x) = r * p (u,x) := by
    rw [hatom]; simp [erasureChannel_some, r, mul_comm]
  have hm (s : PMF U) : ∑ u, s u = 1 := by simpa only [tsum_fintype] using s.tsum_coe
  have hY0 : (q.map Prod.snd) none = e := by
    simp only [PMF.map_snd_apply, h0, ← Finset.mul_sum, hm, mul_one]
  have hY1 (x : X) : (q.map Prod.snd) (some x) = r * (p.map Prod.snd) x := by
    simp only [PMF.map_snd_apply, h1, Finset.mul_sum]
  have hU : q.map Prod.fst = p.map Prod.fst := by
    ext u
    simp only [PMF.map_fst_apply, Fintype.sum_option, h0, h1, ← Finset.mul_sum, PMF.map_fst_apply,
      ← add_mul, r, add_tsub_cancel_of_le he, one_mul]
  have hY : shannonEntropy (q.map Prod.snd) * Real.log 2 = Real.negMulLog e.toReal +
      Real.negMulLog r.toReal + r.toReal * (shannonEntropy (p.map Prod.snd) * Real.log 2) := by
    rw [shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Fintype.sum_option, hY0]
    simp_rw [hY1]; rw [scaledEntropy]; ring
  have hJ : shannonEntropy q * Real.log 2 = Real.negMulLog e.toReal +
      e.toReal * (shannonEntropy (p.map Prod.fst) * Real.log 2) + Real.negMulLog r.toReal +
      r.toReal * (shannonEntropy p * Real.log 2) := by
    rw [shannonEntropy, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Fintype.sum_prod_type]
    simp_rw [Fintype.sum_option, h0, h1]
    rw [Finset.sum_add_distrib, scaledEntropy, ← Fintype.sum_prod_type (f := fun t : U × X =>
      Real.negMulLog (r * p t).toReal), scaledEntropy]; ring
  change finiteMutualInformation q = _
  rw [finiteMutualInformation_eq, finiteMutualInformation_eq, hU]
  have hr : r.toReal = 1 - e.toReal := by simp [r, ENNReal.toReal_sub_of_le he ENNReal.one_ne_top]
  apply (mul_left_inj' (Real.log_pos one_lt_two).ne').mp
  rw [hr] at hY hJ
  linarith only [hY, hJ]

end InformationTheory
