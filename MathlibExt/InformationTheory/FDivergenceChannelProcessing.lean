/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open Finset MathlibExt.InformationTheory.FDivergence
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

/-- **Processing both laws through one noisy channel.** Let $P,Q$ be laws on a finite input
alphabet, with $P(x)=0$ whenever $Q(x)=0$, and let the common channel have a finite output
alphabet. For a real-valued function $f$ convex on $[0,\infty)$, write $D_f(R\|S)$ for the sum
of $S(z)f(R(z)/S(z))$ over letters with $S(z)>0$, using the supplied value $f(0)$.
Retaining the input alongside the output preserves this quantity; keeping only the output
cannot increase it. Zero transition probabilities are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1, Proposition 7.2(5), (7.10), p. 118; §7.2, Theorem 7.4, (7.15),
p. 120, which state these comparisons for convex $f$ with $f(1)=0$ and
$f(0)=\lim_{t\downarrow0}f(t)$. The finite-sum version without these two conventions is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fDiv_channel_processing {A B : Type*} [Fintype A] [Fintype B] (P Q : PMF A)
    (K : A → PMF B) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hac : ∀ x, Q x = 0 → P x = 0) :
    let p := fun x => (P x).toReal
    let q := fun x => (Q x).toReal
    let k := fun x y => (K x y).toReal
    fDiv f (fun t : A × B => p t.1 * k t.1 t.2) (fun t => q t.1 * k t.1 t.2) = fDiv f p q ∧
    fDiv f (fun y => ((P.bind K) y).toReal) (fun y => ((Q.bind K) y).toReal) ≤ fDiv f p q := by
  classical
  let p := fun x => (P x).toReal
  let q := fun x => (Q x).toReal
  let k := fun x y => (K x y).toReal
  let r := fun x => p x / q x
  have cancel (x) : q x * r x = p x := by
    by_cases h : Q x = 0
    · simp [p,q,r,h,hac x h]
    · change q x * (p x / q x) = p x
      have hn : q x ≠ 0 := (ENNReal.toReal_pos h (Q.apply_ne_top x)).ne'
      field_simp
  have joint (x y) : q x * k x y * f (p x * k x y / (q x * k x y)) =
      q x * f (r x) * k x y := by
    by_cases h : k x y = 0
    · simp [h]
    · rw [mul_div_mul_right _ _ h]; ring
  have total : (∑ y, ∑ x, q x * f (r x) * k x y) = fDiv f p q := by
    rw [sum_comm]; unfold fDiv
    exact sum_congr rfl fun x _ => by rw [← mul_sum, show ∑ y, k x y = 1 from sum_toReal_eq_one _,
      mul_one]
  constructor
  · unfold fDiv; rw [Fintype.sum_prod_type]
    change (∑ x, ∑ y, q x * k x y * f (p x * k x y / (q x * k x y))) = _
    simp_rw [joint]; rw [sum_comm]; exact total
  · have output (R : PMF A) (y : B) : ((R.bind K) y).toReal = ∑ x, (R x).toReal * k x y := by
      simp only [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun x _ =>
        ENNReal.mul_ne_top (R.apply_ne_top x) ((K x).apply_ne_top y), ENNReal.toReal_mul, k]
    change fDiv f _ _ ≤ fDiv f p q
    rw [← total]; unfold fDiv; simp only [output]
    apply sum_le_sum; intro y _
    let w := fun x => q x * k x y
    let z := ∑ x, w x
    have w0 : ∀ x, 0 ≤ w x := fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hr (x) : w x * r x = p x * k x y := by
      change q x * k x y * r x = _; rw [mul_right_comm, cancel]
    change z * f ((∑ x, p x * k x y) / z) ≤ _
    rcases (sum_nonneg (fun x _ => w0 x)).eq_or_lt with hz | hz
    · have h0 : ∀ x, w x = 0 := fun x => le_antisymm
          ((single_le_sum (fun x _ => w0 x) (mem_univ x)).trans hz.ge) (w0 x)
      change 0 = z at hz
      rw [← hz, zero_mul]; apply sum_nonneg; intro x _
      rw [mul_right_comm]; change 0 ≤ w x * f (r x); simp [h0]
    · change 0 < z at hz
      have H := hf.map_sum_le (t := univ) (w := fun x => w x / z) (p := r)
        (fun x _ => div_nonneg (w0 x) hz.le) (by rw [← sum_div, show ∑ x, w x = z from rfl,
          div_self hz.ne']) (fun x _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have avg (g : A → ℝ) : ∑ x, (w x / z) • g x = (∑ x, w x * g x) / z := by
        rw [sum_div]; exact sum_congr rfl fun x _ => by rw [smul_eq_mul]; ring
      rw [avg, avg] at H; simp_rw [hr] at H
      rw [le_div_iff₀ hz] at H
      rw [mul_comm]; exact H.trans_eq (sum_congr rfl (fun x _ => mul_right_comm ..))

end InformationTheory
