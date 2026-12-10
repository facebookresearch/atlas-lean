/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Discrepancy
public import MathlibExt.Computability.CommunicationComplexity.Minimax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Convexity Discrepancy

private lemma signed_bound {X Y : Type*} [Fintype X] [Fintype Y] (μ : StdSimplex ℝ (X × Y))
    (f : X → Y → Bool) (p : Protocol X Y) {γ : ℝ} (hγ : 0 ≤ γ)
    (bound : ∀ (A : Finset X) (B : Finset Y),
      |∑ z ∈ A ×ˢ B, μ.weights z * bitSign (f z.1 z.2)| ≤ γ) :
    1 - 2 * distError μ p f ≤ 2 ^ p.depth * γ := by
  classical
  let s (z : X × Y) := μ.weights z * bitSign (f z.1 z.2)
  let g (z : X × Y) := bitSign (p.eval z.1 z.2) * s z
  have tot : (∑ z, g z) = 1 - 2 * distError μ p f := by
    rw [distError, mul_sum, ← μ.total_of_fintype, ← sum_sub_distrib]
    apply sum_congr rfl; intro z _
    cases hp : p.eval z.1 z.2 <;> cases hf : f z.1 z.2 <;>
      simp [g,s,bitSign,errorIndicator,hp,hf] <;> ring
  have per (t : List Bool) :
      ∑ z ∈ univ.filter (fun z : X × Y => p.transcript z.1 z.2 = t), g z ≤ γ := by
    let R := univ.filter (fun z : X × Y => p.transcript z.1 z.2 = t)
    by_cases h : R.Nonempty
    · obtain ⟨u,hu⟩ := h
      let A := univ.filter fun x => ∃ y, p.transcript x y = t
      let B := univ.filter fun y => ∃ x, p.transcript x y = t
      have eq : R = A ×ˢ B := by
        ext z; simp only [R,A,B,mem_product,mem_filter,mem_univ,true_and]
        exact p.transcript_eq_iff ..
      have constant (z) (hz : z ∈ R) : p.eval z.1 z.2 = p.eval u.1 u.2 :=
        p.eval_eq_of_transcript_eq ((mem_filter.mp hz).2.trans (mem_filter.mp hu).2.symm)
      change ∑ z ∈ R, g z ≤ γ
      calc _ = bitSign (p.eval u.1 u.2) * ∑ z ∈ R, s z := by
              rw [mul_sum]; exact sum_congr rfl fun z hz => by simp [g,constant z hz]
        _ ≤ |∑ z ∈ R, s z| := by cases p.eval u.1 u.2 <;> simp [bitSign,le_abs_self,neg_le_abs]
        _ ≤ _ := eq ▸ bound A B
    · change ∑ z ∈ R, g z ≤ γ
      simpa [not_nonempty_iff_eq_empty.mp h] using hγ
  rw [← tot, ← sum_fiberwise_of_maps_to (t := p.leaves) (g := fun z : X × Y => p.transcript z.1 z.2)
    (fun z _ => p.transcript_mem_leaves z.1 z.2)]
  exact (sum_le_sum (fun t _ => per t)).trans (by
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast p.card_leaves_le) hγ)

/-- **Distributional discrepancy bound.** For any finite joint input law, suppose every rectangle
has absolute signed mass at most $\gamma>0$. A randomized protocol whose average error under
that law is at most $\varepsilon<1/2$ has worst-case communication cost at least
$\log_2((1-2\varepsilon)/\gamma)$. Input coordinates need not be independent or uniform.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 5, Theorem 5.2, pp. 63–64.
This is the two-party rectangle case, averaging also over finite protocol randomness. -/
theorem distributional_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : StdSimplex ℝ (X × Y)) (f : X → Y → Bool) (P : RandomizedProtocol X Y) {ε γ : ℝ}
    (hγ : 0 < γ) (he : ε < 1 / 2) (herr : P.weights.sum (fun p w => w * distError μ p f) ≤ ε)
    (hb : ∀ (A : Finset X) (B : Finset Y), |∑ z ∈ A ×ˢ B, μ.weights z * bitSign (f z.1 z.2)| ≤ γ) :
    Real.logb 2 ((1 - 2 * ε) / γ) ≤ P.cost := by
  classical
  have good (p) (hp : p ∈ P.weights.support) : 1 - 2 * distError μ p f ≤ 2 ^ P.cost * γ :=
    (signed_bound μ f p hγ.le hb).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (show p.depth ≤ P.cost from le_sup hp)) hγ.le)
  have one : ∑ p ∈ P.weights.support, P.weights p = 1 := P.total
  have avg : (∑ p ∈ P.weights.support, P.weights p * (1 - 2 * distError μ p f)) ≤
      ∑ p ∈ P.weights.support, P.weights p * (2 ^ P.cost * γ) :=
    sum_le_sum (s := P.weights.support) fun p hp =>
    mul_le_mul_of_nonneg_left (good p hp) (P.weights_nonneg p)
  simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, one, one_mul] at avg
  have eq (p) : P.weights p * (2 * distError μ p f) = 2 * (P.weights p * distError μ p f) := by ring
  simp_rw [eq] at avg
  rw [← mul_sum] at avg
  apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos (by linarith) hγ)).mpr
  rw [Real.rpow_natCast, div_le_iff₀ hγ]
  change (∑ p ∈ P.weights.support, P.weights p * distError μ p f) ≤ ε at herr
  linarith

end MathlibExt.Computability.CommunicationComplexity
