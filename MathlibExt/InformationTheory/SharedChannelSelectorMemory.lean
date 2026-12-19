/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.MapBind
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section

open scoped BigOperators ENNReal

namespace InformationTheory

private theorem selector_mass_sum {A : Type*} [Fintype A] (p : PMF A) :
    (∑ a, (p a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),
    ← tsum_fintype (L := .unconditional A), p.tsum_coe, ENNReal.toReal_one]

private theorem selector_variance {A : Type*} [Fintype A]
    (p : PMF A) (f : A → ℝ) (c : ℝ) (hc : (∑ s, (p s).toReal * f s) = c) :
    (∑ s, (p s).toReal * f s ^ 2) - c ^ 2 =
      ∑ s, (p s).toReal * (f s - c) ^ 2 := by
  have h :
      (∑ s, (p s).toReal * (f s - c) ^ 2) =
        (∑ s, (p s).toReal * f s ^ 2) -
          (∑ s, (p s).toReal * f s) * (2 * c) +
          (∑ s, (p s).toReal) * c ^ 2 := by
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h, hc, selector_mass_sum]
  ring

/-- **Block laws of a channel selected once per block.**
Let $S$ and $Y$ be finite types and $X$ any type, let $\pi$ be a law on $S$, and for each
selector $s$ and input $a$ let $W_s(\cdot\mid a)$ be a law on $Y$. For an input word $x$ of
length $n$, the block mass of an output word $y$ is
$B_n(x,y)=\sum_s\pi(s)\prod_i W_s(y_i\mid x_i)$: one selector is drawn from $\pi$, with the same
law for every input word, and given that draw the outputs are independent. Let
$\mu_a=\sum_s\pi(s)W_s(\cdot\mid a)$ be the averaged channel. Then:
- for any prepended input, summing $B_{n+1}$ over the prepended output gives $B_n(x,y)$;
- applying the same permutation to the input and output coordinates leaves $B_n(x,y)$ unchanged;
- for every input $a$ and output $b$, $B_2((a,a),(b,b))-\mu_a(b)^2$ equals
  $\sum_s\pi(s)\,(W_s(b\mid a)-\mu_a(b))^2$;
- $B_n(x,y)=\prod_i\mu_{x_i}(y_i)$ for all $n$, $x$, $y$ if and only if for each input $a$ there
  are laws $u$, $v$ on $Y$ with $B_2((a,a),(b,c))=u(b)\,v(c)$ for all outputs $b$, $c$;
- the latter holds if and only if $W_s=\mu$ for every selector $s$ with $\pi(s)\ne0$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
Exercise IV.18(a), (IV.5), p. 465, asks about stationarity and memorylessness
for a fair blockwise mixture of two DMCs with different capacities and a
common maximizing input. The finite-selector characterization, including
zero selector weights and the variance identity, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem shared_channel_selector_memory {S X Y : Type*} [Fintype S] [Fintype Y]
    (π : PMF S) (W : S → X → PMF Y) :
    let B (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :=
      ∑ s, (π s).toReal * ∏ i, ((W s (x i)) (y i)).toReal
    let μ (a : X) := π.bind (fun s => W s a)
    let J (a : X) (b c : Y) := B 2 (fun _ => a) ![b, c]
    let Full := ∀ (n : ℕ) (x : Fin n → X) (y : Fin n → Y),
      B n x y = ∏ i, ((μ (x i)) (y i)).toReal
    let Two := ∀ a : X, ∃ u v : PMF Y, ∀ b c, J a b c = (u b).toReal * (v c).toReal
    (∀ (n : ℕ) (a : X) (x : Fin n → X) (y : Fin n → Y),
      (∑ b : Y, B (n + 1) (Fin.cons a x) (Fin.cons b y)) = B n x y) ∧
    (∀ (n : ℕ) (e : Equiv.Perm (Fin n)) (x : Fin n → X) (y : Fin n → Y),
      B n (x ∘ e) (y ∘ e) = B n x y) ∧
    (∀ a b, J a b b - ((μ a) b).toReal ^ 2 =
      ∑ s, (π s).toReal * (((W s a) b).toReal - ((μ a) b).toReal) ^ 2) ∧
    (Full ↔ Two) ∧ (Two ↔ ∀ s, π s ≠ 0 → W s = μ) := by
  classical
  let B (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :=
    ∑ s, (π s).toReal * ∏ i, ((W s (x i)) (y i)).toReal
  let μ (a : X) := π.bind (fun s => W s a)
  let J (a : X) (b c : Y) := B 2 (fun _ => a) ![b, c]
  let Full := ∀ (n : ℕ) (x : Fin n → X) (y : Fin n → Y),
    B n x y = ∏ i, ((μ (x i)) (y i)).toReal
  let Two := ∀ a : X, ∃ u v : PMF Y, ∀ b c, J a b c = (u b).toReal * (v c).toReal
  have mean (a : X) (b : Y) :
      (∑ s, (π s).toReal * ((W s a) b).toReal) = ((μ a) b).toReal :=
    (PMF.toReal_bind_apply_of_fintype π (fun s => W s a) b).symm
  have pair (a : X) (b c : Y) :
      J a b c = ∑ s, (π s).toReal * (((W s a) b).toReal * ((W s a) c).toReal) := by
    simp [J, B, Fin.prod_univ_two]
  have marg (a : X) (b : Y) : (∑ c, J a b c) = ((μ a) b).toReal := by
    simp_rw [pair]
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, selector_mass_sum, mul_one] using mean a b
  have symmJ (a : X) (b c : Y) : J a b c = J a c b := by
    rw [pair, pair]
    exact Finset.sum_congr rfl fun s _ => by ring
  have gap (a : X) (b : Y) :
      J a b b - ((μ a) b).toReal ^ 2 =
        ∑ s, (π s).toReal * (((W s a) b).toReal - ((μ a) b).toReal) ^ 2 := by
    rw [pair]
    simpa only [pow_two] using
      selector_variance π (fun s => ((W s a) b).toReal) _ (mean a b)
  have rigid (h : Two) : ∀ s, π s ≠ 0 → W s = μ := by
    intro s hs
    funext a
    obtain ⟨u, v, huv⟩ := h a
    have hu (b : Y) : (u b).toReal = ((μ a) b).toReal := by
      calc
        _ = ∑ c, (u b).toReal * (v c).toReal := by
          rw [← Finset.mul_sum, selector_mass_sum, mul_one]
        _ = ∑ c, J a b c := Finset.sum_congr rfl fun c _ => (huv b c).symm
        _ = _ := marg a b
    have hv (b : Y) : (v b).toReal = ((μ a) b).toReal := by
      calc
        _ = ∑ c, (u c).toReal * (v b).toReal := by
          rw [← Finset.sum_mul, selector_mass_sum, one_mul]
        _ = ∑ c, J a b c := Finset.sum_congr rfl fun c _ =>
          (huv c b).symm.trans (symmJ a c b)
        _ = _ := marg a b
    apply PMF.ext
    intro b
    have hdiag : J a b b = ((μ a) b).toReal ^ 2 := by rw [huv, hu, hv, pow_two]
    have hz : (∑ t, (π t).toReal * (((W t a) b).toReal - ((μ a) b).toReal) ^ 2) = 0 := by
      rw [← gap, hdiag, sub_self]
    have hnon (t : S) :
        0 ≤ (π t).toReal * (((W t a) b).toReal - ((μ a) b).toReal) ^ 2 :=
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hcell := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hnon t)).mp hz s
      (Finset.mem_univ s)
    have hsq := (mul_eq_zero.mp hcell).resolve_left
      (ENNReal.toReal_pos hs (π.apply_ne_top s)).ne'
    apply (ENNReal.toReal_eq_toReal_iff' ((W s a).apply_ne_top b) ((μ a).apply_ne_top b)).mp
    nlinarith only [hsq, sq_nonneg (((W s a) b).toReal - ((μ a) b).toReal),
      sq_eq_zero_iff.mp hsq]
  have allBlocks (h : ∀ s, π s ≠ 0 → W s = μ) : Full := by
    intro n x y
    calc
      B n x y = ∑ s, (π s).toReal * ∏ i, ((μ (x i)) (y i)).toReal := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : π s = 0
        · simp [hs]
        · rw [h s hs]
      _ = _ := by rw [← Finset.sum_mul, selector_mass_sum, one_mul]
  have twoOfFull (h : Full) : Two := by
    intro a
    refine ⟨μ a, μ a, fun b c => ?_⟩
    simpa only [J, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      h 2 (fun _ => a) ![b, c]
  refine ⟨?_, ?_, gap, ⟨twoOfFull, fun h => allBlocks (rigid h)⟩,
    ⟨rigid, fun h => twoOfFull (allBlocks h)⟩⟩
  · intro n a x y
    change (∑ b : Y, B (n + 1) (Fin.cons a x) (Fin.cons b y)) = B n x y
    unfold B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
      ← Finset.sum_mul, selector_mass_sum, one_mul]
  · intro n e x y
    change B n (x ∘ e) (y ∘ e) = B n x y
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (fun r : ℝ => (π s).toReal * r)
      (Equiv.prod_comp e (fun i => ((W s (x i)) (y i)).toReal))

end InformationTheory
