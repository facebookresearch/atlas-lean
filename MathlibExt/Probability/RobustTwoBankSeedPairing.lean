/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Uniform bias bands for pooled seed labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, seed and hash output, p. 178. Vadhan keeps the hash label alongside its output. The
two-bank pairing experiment and its exact feasibility test are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.RobustTwoBankSeedPairing
open Finset

/-- **Bias of an output conditional on a pooled seed label.** The two possible seeds
have scores $x,y$; the conditional probability of selecting the first bank is $t$.
The score may be a signed bias or the probability of output one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, seed and hash output, p. 178. Vadhan keeps seed labels with hash outputs. The two-bank
pooling model is defined here. -/
def pooled (t x y : ℝ) := t*x+(1-t)*y

/-- **A single reversed-rank pairing witnesses every feasible robust band.** For two
nondecreasing lists of real seed scores of the same finite length, choose a bijection
and pool the matched scores. Require all pooled values to lie in the same closed band
for every first-bank weight between specified endpoints in the unit interval. Such a
bijection exists exactly when reversed ranks satisfy the band at both endpoints. No
strict inequalities between successive scores or distinct endpoints are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, seed and hash output, p. 178. Vadhan studies the joint seed and output law. Robust rank
pairing for coarsened seed labels is proved here. -/
theorem bands {n : ℕ} (x y : Fin n → ℝ) (sx : Monotone x) (sy : Monotone y)
    (a b l u : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∃ σ : Equiv.Perm (Fin n),∀ i t,t ∈ Set.Icc a b → pooled t (x i) (y (σ i)) ∈ Set.Icc l u) ↔
      ∀ i, pooled a (x i) (y i.rev) ∈ Set.Icc l u ∧ pooled b (x i) (y i.rev) ∈ Set.Icc l u := by
  have mono t (h : t ∈ Set.Icc a b) (i j k m : Fin n) (ij : i≤j) (km : k≤m) :
      pooled t (x i) (y k) ≤ pooled t (x j) (y m) :=
    add_le_add (mul_le_mul_of_nonneg_left (sx ij) (ha.trans h.1))
      (mul_le_mul_of_nonneg_left (sy km) (sub_nonneg.mpr (h.2.trans hb)))
  constructor
  · rintro ⟨σ,fit⟩ i
    have low : ∃ j : Fin n, j ≤ i ∧ σ j ≤ i.rev := by
      by_contra! bad
      have h := card_le_card_of_injOn (s := Iic i) (t := Ioi i.rev) σ
        (fun j hj ↦ mem_Ioi.mpr (bad j (mem_Iic.mp hj))) σ.injective.injOn
      rw [Fin.card_Iic,Fin.card_Ioi,Fin.val_rev] at h; omega
    have high : ∃ j : Fin n, i ≤ j ∧ i.rev ≤ σ j := by
      by_contra! bad
      have h := card_le_card_of_injOn (s := Ici i) (t := Iio i.rev) σ
        (fun j hj ↦ mem_Iio.mpr (bad j (mem_Ici.mp hj))) σ.injective.injOn
      rw [Fin.card_Ici,Fin.card_Iio,Fin.val_rev] at h; omega
    obtain ⟨j,ji,lo⟩ := low; obtain ⟨k,ik,hi⟩ := high
    have within t (h : t ∈ Set.Icc a b) : pooled t (x i) (y i.rev) ∈ Set.Icc l u :=
      ⟨(fit j t h).1.trans (mono t h _ _ _ _ ji lo),
        (mono t h _ _ _ _ ik hi).trans (fit k t h).2⟩
    exact ⟨within a ⟨le_rfl,hab⟩,within b ⟨hab,le_rfl⟩⟩
  · intro ends; refine ⟨Fin.revPerm,?_⟩; intro i t h; change pooled t (x i) (y i.rev) ∈ _
    obtain ⟨⟨la,ua⟩,⟨lb,ub⟩⟩ := ends i; obtain ⟨at',tb⟩ := h; dsimp only [pooled] at *
    rcases le_total (x i) (y i.rev) with xy|yx
    · constructor <;> nlinarith only [lb,ua,mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr tb),
        mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr at')]
    · constructor <;> nlinarith only [la,ub,mul_nonneg (sub_nonneg.mpr yx) (sub_nonneg.mpr tb),
        mul_nonneg (sub_nonneg.mpr yx) (sub_nonneg.mpr at')]

end MathlibExt.Probability.RobustTwoBankSeedPairing
