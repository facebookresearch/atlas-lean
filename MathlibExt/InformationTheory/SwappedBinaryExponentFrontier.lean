/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.Linarith

namespace InformationTheory

open Real Set MathlibExt.InformationTheory

private lemma coins {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    bernoulliKL x (1/3) = -binEntropy x + log 3 - (1-x)*log 2 ∧
    bernoulliKL x (2/3) = -binEntropy x + log 3 - x*log 2 := by
  have ho : 0 < 1-x := sub_pos.mpr hx.2
  have l₁ : log ((1:ℝ)/3) = -log 3 := by rw [one_div,log_inv]
  have l₂ : log ((2:ℝ)/3) = log 2 - log 3 := log_div (by norm_num) (by norm_num)
  constructor <;> unfold bernoulliKL <;>
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub] <;>
    simp only [negMulLog_def] <;>
    norm_num only [show (1:ℝ)-1/3=2/3 by norm_num,show (1:ℝ)-2/3=1/3 by norm_num] <;>
    rw [log_div hx.1.ne' (by norm_num),log_div ho.ne' (by norm_num),l₁,l₂] <;> ring

private lemma firstIncreasing : StrictMonoOn (fun x => bernoulliKL x (1/3)) (Icc (1/3) (2/3)) := by
  let f := fun x => -binEntropy x + log 3 - (1-x)*log 2
  have d (x : ℝ) (hz : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f (log x - log (1-x) + log 2) x := by
    have h := (hasDerivAt_binEntropy hz.1.ne' hz.2.ne).neg.add_const (log 3)
    have hh := h.sub (((hasDerivAt_id' x).const_sub 1).mul_const (log 2))
    convert hh using 1; simp
  have hf : StrictMonoOn f (Icc (1/3) (2/3)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · intro x hx
      exact (d x ⟨by linarith [hx.1],by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx;rw [interior_Icc] at hx
      have h01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      rw [(d x h01).deriv]
      have hlog := log_lt_log (sub_pos.mpr h01.2) (show 1-x < x*2 by linarith [hx.1])
      rw [log_mul h01.1.ne' (by norm_num)] at hlog;linarith only [hlog]
  intro x hx y hy lt
  dsimp only
  rw [(coins (x := x) ⟨by linarith [hx.1],by linarith [hx.2]⟩).1,
    (coins (x := y) ⟨by linarith [hy.1],by linarith [hy.2]⟩).1]
  exact hf hx hy lt

/-- **The Bernoulli one-third versus two-thirds divergence frontier has an explicit equation.**
In the likelihood-threshold range, the two error-exponent coordinates are the divergences
from the threshold type to the two hypotheses. Their difference determines that type
uniquely. Writing $k=\ln 2$ and $s=E_0-E_1$, the frontier is cut out by $|s|\le k/3$ and
$E_0+E_1=2\ln3-k-2h((1+s/k)/2)$, with binary entropy in nats. Along the curve the first
coordinate strictly increases and the second strictly decreases.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.17(b,c), p. 333, asks to eliminate the parameter
of the exponent curve and identify its divergence representation. The finite-dimensional
curve is computed here; a new proof of the operational large-deviation theorem is not claimed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem swapped_binary_exponent_frontier :
    let k := log 2
    let A := fun x => bernoulliKL x (1/3)
    let B := fun x => bernoulliKL x (2/3)
    let I := Icc (1/3:ℝ) (2/3)
    StrictMonoOn A I ∧ StrictAntiOn B I ∧ ∀ e₀ e₁ : ℝ,
      (∃ x ∈ I, A x = e₀ ∧ B x = e₁) ↔
      |e₀-e₁| ≤ k/3 ∧ e₀+e₁ = 2*log 3-k-2*binEntropy ((1+(e₀-e₁)/k)/2) := by
  intro k A B I
  have hk : 0 < k := log_pos (by norm_num)
  have mid {x : ℝ} (h : x ∈ I) : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [h.1],by linarith [h.2]⟩
  have flip {x : ℝ} (h : x ∈ I) : 1-x ∈ I := ⟨by linarith [h.2],by linarith [h.1]⟩
  have sym {x : ℝ} (h : x ∈ I) : B x = A (1-x) := by
    dsimp only [A,B]
    rw [(coins (mid h)).2,(coins (mid (flip h))).1,binEntropy_one_sub,sub_sub_cancel]
  refine ⟨firstIncreasing,?_,?_⟩
  · intro x hx y hy lt;rw [sym hx,sym hy];exact firstIncreasing (flip hy) (flip hx) (by linarith)
  · intro e₀ e₁
    let t := (1+(e₀-e₁)/k)/2
    have id : (2*t-1)*k=e₀-e₁ := by dsimp only [t];field_simp [hk.ne'];ring
    have lims (x : ℝ) (hx : x ∈ I) : |(2*x-1)*k| ≤ k/3 := by
      rw [abs_le];constructor <;> nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) hk.le,
        mul_nonneg (sub_nonneg.mpr hx.2) hk.le]
    have pair {x : ℝ} (hx : x ∈ I) : A x-B x=(2*x-1)*k ∧
        A x+B x=2*log 3-k-2*binEntropy x := by
      dsimp only [A,B,k];rw [(coins (mid hx)).1,(coins (mid hx)).2];constructor <;> ring
    constructor
    · rintro ⟨x,hx,p,q⟩;have pp := pair hx;rw [p,q] at pp
      have ht : t=x := by have eq := mul_right_cancel₀ hk.ne' (id.trans pp.1);linarith
      refine ⟨pp.1 ▸ lims x hx,?_⟩
      change e₀+e₁=2*log 3-k-2*binEntropy t
      rw [ht];exact pp.2
    · rintro ⟨hab,hs⟩;rw [←id,abs_le] at hab
      have ht : t ∈ I := by
        constructor
        · by_contra! h;have z := mul_pos (sub_pos.mpr h) hk;nlinarith only [z,hab.1]
        · by_contra! h;have z := mul_pos (sub_pos.mpr h) hk;nlinarith only [z,hab.2]
      obtain ⟨d,s⟩ := pair ht;change e₀+e₁=2*log 3-k-2*binEntropy t at hs
      exact ⟨t,ht,by linarith only [d,s,id,hs],by linarith only [d,s,id,hs]⟩

end InformationTheory
