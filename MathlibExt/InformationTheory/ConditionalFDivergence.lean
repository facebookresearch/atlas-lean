/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
public import Mathlib.Probability.ProbabilityMassFunction.Basic

namespace InformationTheory

open MathlibExt.InformationTheory.FDivergence Finset

private lemma perspective_sum {A : Type*} [Fintype A] (a b : A → ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hz : ∀ x, b x = 0 → a x = 0) :
    (∑ x, b x) * f ((∑ x, a x) / ∑ x, b x) ≤ ∑ x, b x * f (a x / b x) := by
  classical
  let S := univ.filter fun x => b x ≠ 0
  have trim (g : A → ℝ) (h : ∀ x, b x = 0 → g x = 0) : ∑ x ∈ S, g x = ∑ x, g x :=
    sum_subset (subset_univ _) (fun x hx hS => h x (by simpa [S,hx] using hS))
  have h0 : ∀ x, b x = 0 → b x * f (a x / b x) = 0 := fun x hx => by simp [hx]
  rw [← trim a hz, ← trim b (fun _ h => h), ← trim _ h0]
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he]
  · exact sum_mul_comp_div_le hf S hn (fun x _ => ha x) (fun x hx =>
      lt_of_le_of_ne (hb x) (Ne.symm (mem_filter.mp hx).2))

/-- **Revealing the mixing index in an f-divergence.** Let $f$ be convex on $[0,\infty)$. Mix
pairs of finite output laws $(P_i,Q_i)$ using the same prior $\pi$ on $i$, and assume
$P_i(a)=0$ whenever $Q_i(a)=0$ and $\pi(i)>0$. The divergence of the joint laws with the index
revealed is the average of the component divergences; the divergence between the output
mixtures is no greater. Zero-weight rows and shared zero atoms are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.1, Proposition 7.2(4), (7.9), p. 117, gives the joint-law identity; §7.2,
Theorem 7.5(c), pp. 120–121, gives the marginal bound. Here both the index set and the output
alphabet are finite. Active rows satisfy support inclusion, and the real generator is convex on
$[0,∞)$; neither $f(1)=0$ nor a right-limit convention for $f(0)$ is needed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditional_fDiv_mixture {I A : Type*} [Fintype I] [Fintype A]
    (π : PMF I) (P Q : I → PMF A) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hs : ∀ i, π i ≠ 0 → ∀ a, Q i a = 0 → P i a = 0) :
    let w := fun i => (π i).toReal
    let p := fun i a => (P i a).toReal
    let q := fun i a => (Q i a).toReal
    let D := ∑ i, w i * fDiv f (p i) (q i)
    fDiv f (fun t : I × A => w t.1 * p t.1 t.2) (fun t => w t.1 * q t.1 t.2) = D ∧
    fDiv f (fun a => ∑ i, w i * p i a) (fun a => ∑ i, w i * q i a) ≤ D := by
  dsimp only
  let w := fun i => (π i).toReal
  let p := fun i a => (P i a).toReal
  let q := fun i a => (Q i a).toReal
  have split (i a) : w i * q i a * f (w i * p i a / (w i * q i a)) =
      w i * (q i a * f (p i a / q i a)) := by
    by_cases h : w i = 0
    · simp [h]
    · rw [mul_div_mul_left _ _ h, mul_assoc]
  constructor
  · unfold fDiv; rw [Fintype.sum_prod_type]
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => split i a
  · unfold fDiv; simp only [mul_sum]; rw [sum_comm (f := fun i a =>
      (π i).toReal * ((Q i a).toReal * f ((P i a).toReal / (Q i a).toReal)))]
    refine sum_le_sum fun a _ => (perspective_sum (fun i => w i * p i a) (fun i => w i * q i a)
      hf (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_).trans_eq ?_
    · intro i hz
      rcases mul_eq_zero.mp hz with hw | hq
      · rw [hw, zero_mul]
      · by_cases hp : π i = 0
        · simp [w, hp]
        · have he := hs i hp a ((ENNReal.toReal_eq_zero_iff _).mp hq |>.resolve_right
            ((Q i).apply_ne_top a))
          simp [p, he]
    · exact sum_congr rfl fun i _ => split i a

end InformationTheory
