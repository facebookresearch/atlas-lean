/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.EntropyReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

/-! # Deterministic quantizers under joint logarithmic loss -/

namespace InformationTheory

open scoped BigOperators ENNReal

private theorem probability_surprisal_mul {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    surprisal (a * b) = surprisal a + surprisal b := by
  by_cases h0 : a = 0
  · simp [h0, surprisal_zero]
  by_cases h1 : b = 0
  · simp [h1, surprisal_zero]
  have ar := ENNReal.toReal_ne_zero.mpr ⟨h0, ne_top_of_le_ne_top ENNReal.one_ne_top ha⟩
  have br := ENNReal.toReal_ne_zero.mpr ⟨h1, ne_top_of_le_ne_top ENNReal.one_ne_top hb⟩
  have nn (v : ℝ≥0∞) (hv : v ≤ 1) : 0 ≤ -Real.logb 2 v.toReal := by
    apply neg_nonneg.mpr
    apply Real.logb_nonpos one_lt_two ENNReal.toReal_nonneg
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hv
  rw [surprisal_of_ne_zero (mul_ne_zero h0 h1), surprisal_of_ne_zero h0,
    surprisal_of_ne_zero h1, ENNReal.toReal_mul, Real.logb_mul ar br, neg_add,
    ENNReal.ofReal_add (nn a ha) (nn b hb)]

private theorem push_score {α M : Type*} [Fintype α] [Fintype M] (p : PMF α)
    (f : α → M) (v : M → ℝ≥0∞) :
    (∑ m, (p.map f) m * v m) = ∑ x, p x * v (f x) := by
  classical
  simp only [PMF.map_apply, tsum_fintype, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem self_score {α : Type*} [Fintype α] (p : PMF α) :
    (∑ x, p x * surprisal (p x)) = ENNReal.ofReal (shannonEntropy p) := by
  let _ : MeasurableSpace α := ⊤
  exact (crossEntropy_eq_shannonEntropy_iff p p).mpr rfl

-- Normalize the source on each occupied fiber. The arbitrary row on a null fiber
-- is multiplied by zero in every expected score.
private theorem posterior_rows {α M : Type*} [Finite α] [DecidableEq M]
    (p : PMF α) (f : α → M) :
    ∃ K : M → PMF α, ∀ m x, (p.map f) m * K m x = if m = f x then p x else 0 := by
  classical
  let _ := Fintype.ofFinite α
  let u := p.map f
  have mass (m : M) : (∑ x, if m = f x then p x else 0) = u m := by
    simp only [u, PMF.map_apply, tsum_fintype]
    apply Finset.sum_congr rfl;intro x _;split_ifs <;> rfl
  have row (m : M) :
      ∃ q : PMF α, ∀ x, u m * q x = if m = f x then p x else 0 := by
    by_cases hz : u m = 0
    · refine ⟨p, fun x => ?_⟩
      rw [hz, zero_mul]
      split_ifs with h
      · have hp : p x ≤ u m := h ▸ le_map_apply p f x
        exact (le_antisymm (hp.trans hz.le) bot_le).symm
      · rfl
    · let q : PMF α := PMF.ofFintype
        (fun x => (if m = f x then p x else 0) / u m) (by
          rw [← ENNReal.sum_div, mass, ENNReal.div_self hz (u.apply_ne_top m)])
      refine ⟨q, fun x => ?_⟩
      change u m * ((if m = f x then p x else 0) / u m) = _
      exact ENNReal.mul_div_cancel hz (u.apply_ne_top m)
  choose K hK using row
  exact ⟨K, hK⟩

/-- **Balanced deterministic quantizers are optimal under block log loss.**
Let `p` be a probability distribution on a finite set `α`, and let `M` be a finite nonempty
message alphabet. For an encoder `f : α → M` and a decoder `D : M → PMF α`, the block log loss
`L f D` is `∑ x, p x * surprisal (D (f x) x)`, in bits per block. There is a decoder `K f` for
each encoder `f` such that, for every message `m` and outcome `x`, the product
`(p.map f) m * K f m x` equals `p x` if `m = f x` and `0` otherwise. Thus on each message of
positive probability `K f` is the posterior of the source given that message; rows of messages
of probability zero are unconstrained. Moreover `L f (K f) ≤ L f D` for every decoder `D`, and
`L f (K f)` is exactly `H(p) - H(p.map f)`, where `H` is Shannon entropy in bits. Hence
`L f (K f) ≤ L g (K g)` if and only if `H(p.map g) ≤ H(p.map f)`. In particular, if `p.map f`
is uniform on `M`, then `L f (K f) ≤ L g D` for every encoder `g : α → M` and every decoder `D`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.19(c), p. 549, following (V.6), as motivation. The exercise is a
different statement: it concerns an information rate–distortion equality with the per-symbol
normalization of (V.6). The theorem here compares deterministic encoders with a fixed message
alphabet, with the loss in bits per block, and is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_quantizer_log_loss {α M : Type*} [Fintype α] [Fintype M]
    [Nonempty M] (p : PMF α) :
    let L := fun (f : α → M) (D : M → PMF α) =>
      ∑ x, p x * surprisal (D (f x) x)
    ∃ K : (α → M) → M → PMF α,
      (∀ f x, (p.map f) (f x) * K f (f x) x = p x) ∧
      (∀ f m x, m ≠ f x → (p.map f) m * K f m x = 0) ∧
      (∀ f, L f (K f) = ENNReal.ofReal (shannonEntropy p - shannonEntropy (p.map f)) ∧
        ∀ D, L f (K f) ≤ L f D) ∧
      (∀ f g, L f (K f) ≤ L g (K g) ↔
        shannonEntropy (p.map g) ≤ shannonEntropy (p.map f)) ∧
      ∀ f, p.map f = PMF.uniformFintype M → ∀ g D, L f (K f) ≤ L g D := by
  classical
  intro L
  let _ : MeasurableSpace α := ⊤
  choose K hK using fun f : α → M => posterior_rows p f
  have grouped (f : α → M) (D : M → PMF α) :
      (∑ m, (p.map f) m * crossEntropy (K f m) (D m)) = L f D := by
    simp only [crossEntropy, Finset.mul_sum, ← mul_assoc, hK, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp [L]
  have best (f : α → M) (D : M → PMF α) : L f (K f) ≤ L f D := by
    rw [← grouped f (K f), ← grouped f D]
    refine Finset.sum_le_sum fun m _ => mul_le_mul_right ?_ _
    rw [(crossEntropy_eq_shannonEntropy_iff (K f m) (K f m)).mpr rfl]
    exact shannonEntropy_le_crossEntropy _ _
  have value (f : α → M) :
      L f (K f) = ENNReal.ofReal (shannonEntropy p - shannonEntropy (p.map f)) := by
    let u := p.map f
    have hfactor (x : α) : u (f x) * K f (f x) x = p x := by
      simpa [u] using hK f (f x) x
    have account : ENNReal.ofReal (shannonEntropy u) + L f (K f) =
        ENNReal.ofReal (shannonEntropy p) := by
      rw [← self_score u, push_score p f (fun m => surprisal (u m))]
      change (∑ x, p x * surprisal (u (f x))) +
        (∑ x, p x * surprisal (K f (f x) x)) = _
      rw [← Finset.sum_add_distrib, ← self_score p]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_add, ← probability_surprisal_mul (u.coe_le_one _) ((K f (f x)).coe_le_one _),
        hfactor]
    change L f (K f) = ENNReal.ofReal (shannonEntropy p - shannonEntropy u)
    rw [ENNReal.ofReal_sub _ (shannonEntropy_nonneg u), ← account,
      ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  have ordering (f g : α → M) :
      L f (K f) ≤ L g (K g) ↔ shannonEntropy (p.map g) ≤ shannonEntropy (p.map f) := by
    rw [value f, value g,
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (shannonEntropy_map_le p g))]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨K, fun f x => by simpa using hK f (f x) x,
    fun f m x h => by simpa [h] using hK f m x, fun f => ⟨value f, best f⟩, ordering, ?_⟩
  intro f hf g D
  apply le_trans ((ordering f g).mpr ?_) (best g D)
  rw [(shannonEntropy_eq_logb_card_iff (p.map f)).mpr hf]
  exact shannonEntropy_le_logb_card _

end InformationTheory
