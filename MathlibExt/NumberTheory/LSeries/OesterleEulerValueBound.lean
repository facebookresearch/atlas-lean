/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity

/-!
# Oesterlé's lower bound for the partial Euler product at `s = 1`

Under Oesterlé's condition (C2), let `V > 1` and `P` be a finite set of primes below `U`, with
`α'_p = β'_p = 0` for every `p ∈ P`, and suppose that among the primes below `U` outside `P`, all
Euler factors are identically one except possibly at a single prime, which must be at least `V`
(`MetaMathlibExt.OesterleFundamentalIdentity.LocalShapeBelow`). Then the partial Euler product
satisfies `|G(U, 1)| ≥ ((1 - V^{-1/2}) / (1 + V^{-1/2}))² ∏_{p ∈ P} |G_p(1)|`
(`MetaMathlibExt.OesterleFundamentalIdentity.norm_partialEuler_one_ge`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex

variable {α β α' β' : ℕ → ℂ}

-- **Oesterlé's description of the Euler factors below `U`.** For a finite set `P` of primes and
-- real numbers `U`, `V`: every `p ∈ P` is a prime `< U` with `α'_p = β'_p = 0` (so `G_p` is the
-- polynomial `(1 + α_p p^{-s})(1 + β_p p^{-s})`, the case of a ramified prime); every other prime
-- `p < U` satisfies `p ≥ V` or `G_p = 1` identically (the case of an inert prime); and there is at
-- most one prime `p < U` outside `P` with `G_p` not identically `1` (the split prime of Oesterlé's
-- Lemme 1), every such prime being `≥ V` by the second condition.
def LocalShapeBelow (α β α' β' : ℕ → ℂ) (P : Finset ℕ) (U V : ℝ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ (p : ℝ) < U ∧ α' p = 0 ∧ β' p = 0) ∧
  (∀ p : ℕ, p.Prime → (p : ℝ) < U → p ∉ P → V ≤ p ∨ ∀ s, eulerFactor α β α' β' p s = 1) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → (p : ℝ) < U → (q : ℝ) < U → p ∉ P → q ∉ P →
    ¬ (∀ s, eulerFactor α β α' β' p s = 1) → ¬ (∀ s, eulerFactor α β α' β' q s = 1) → p = q)

-- `t ↦ ((1 - t) / (1 + t))²` is antitone on `[0, 1]`.
private lemma sq_ratio_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ((1 - y) / (1 + y)) ^ 2 ≤ ((1 - x) / (1 + x)) ^ 2 := by
  have h1 : 0 ≤ (1 - y) / (1 + y) := div_nonneg (by linarith) (by linarith)
  have h2 : (1 - y) / (1 + y) ≤ (1 - x) / (1 + x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact pow_le_pow_left₀ h1 h2 2

-- The lower bound `|G_p(1)| ≥ ((1 - p^{-1/2}) / (1 + p^{-1/2}))²` under (C2).
private lemma norm_eulerFactor_one_ge
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) :
    ((1 - (p : ℝ) ^ (-(1 / 2 : ℝ))) / (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))) ^ 2 ≤
      ‖eulerFactor α β α' β' p 1‖ := by
  obtain ⟨ha, hb, ha', hb'⟩ := hC2 p hp
  set r := (p : ℝ) ^ (-(1 / 2 : ℝ))
  have hr : ∀ {a : ℂ}, ‖a‖ ≤ √p → ‖a * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ r := fun {a} h => by
    have := norm_coeff_mul_cpow_le hp h 1
    rw [one_re] at this
    convert this using 2
    norm_num
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have low : ∀ {a : ℂ}, ‖a‖ ≤ √p → 1 - r ≤ ‖1 + a * (p : ℂ) ^ (-(1 : ℂ))‖ := fun {a} h => by
    have := norm_sub_le (1 + a * (p : ℂ) ^ (-(1 : ℂ))) (a * (p : ℂ) ^ (-(1 : ℂ)))
    rw [add_sub_cancel_right, norm_one] at this
    linarith [hr h]
  have up : ∀ {a : ℂ}, ‖a‖ ≤ √p → ‖1 + a * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 + r := fun {a} h =>
    (norm_add_le _ _).trans (by rw [norm_one]; linarith [hr h])
  have hden : 0 < ‖(1 + α' p * (p : ℂ) ^ (-(1 : ℂ))) * (1 + β' p * (p : ℂ) ^ (-(1 : ℂ)))‖ := by
    rw [norm_mul]
    exact mul_pos (by linarith [low ha']) (by linarith [low hb'])
  rw [eulerFactor, norm_div, div_pow, le_div_iff₀ hden, norm_mul, norm_mul]
  have hq : 0 ≤ (1 - r) ^ 2 / (1 + r) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc (1 - r) ^ 2 / (1 + r) ^ 2 *
        (‖1 + α' p * (p : ℂ) ^ (-(1 : ℂ))‖ * ‖1 + β' p * (p : ℂ) ^ (-(1 : ℂ))‖)
      ≤ (1 - r) ^ 2 / (1 + r) ^ 2 * ((1 + r) * (1 + r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (up ha') (up hb') (norm_nonneg _) (by linarith)) hq
    _ = (1 - r) * (1 - r) := by
        have : (1 + r) ≠ 0 := by linarith
        field_simp
    _ ≤ ‖1 + α p * (p : ℂ) ^ (-(1 : ℂ))‖ * ‖1 + β p * (p : ℂ) ^ (-(1 : ℂ))‖ :=
        mul_le_mul (low ha) (low hb) (by linarith) (norm_nonneg _)

/-- **Oesterlé's lower bound for the partial Euler product at 1.** Let `α_p, β_p, α'_p, β'_p`
satisfy Oesterlé's condition (C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, let `G_p` be the Euler
factors and `G(U, s) = ∏_{p<U} G_p(s)` the partial Euler product. Let `V > 1` and `P` be a finite
set of primes below `U`, with `α'_p = β'_p = 0` for every `p ∈ P`. Among the primes below `U`
outside `P`, all factors are identically one except possibly at a single prime, which must be at
least `V` (`LocalShapeBelow`). Then `|G(U, 1)| ≥ α₂ ∏_{p ∈ P} |G_p(1)|` with
`α₂ = ((1 - V^{-1/2}) / (1 + V^{-1/2}))²`.

In Oesterlé's application `P` is the set of primes `p < U` dividing `d` (all of them lie in his
`P(d)`, the largest prime divisor of `d` being `≥ U` by Lemme 1), and the description of the
Euler factors comes from (C1) and Lemme 1.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, with `P(d)` restricted to the primes below `U`
(recomputed). -/
theorem norm_partialEuler_one_ge
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {P : Finset ℕ} {U V : ℝ} (hV : 1 < V) (hshape : LocalShapeBelow α β α' β' P U V) :
    ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2 *
        ∏ p ∈ P, ‖eulerFactor α β α' β' p 1‖ ≤ ‖partialEuler α β α' β' U 1‖ := by
  classical
  obtain ⟨hP, hrest, huniq⟩ := hshape
  set S := (Finset.range ⌈U⌉₊).filter Nat.Prime
  have hPS : P ⊆ S := fun p hp => by
    obtain ⟨hpp, hpU, -⟩ := hP p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hpU), hpp⟩
  set A := (S \ P).filter fun p : ℕ => ¬ ∀ s, eulerFactor α β α' β' p s = 1
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [A, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Nat.lt_ceil] at hp hq
    exact huniq p q hp.1.1.2 hq.1.1.2 hp.1.1.1 hq.1.1.1 hp.1.2 hq.1.2 hp.2 hq.2
  have hrest1 : ∀ p ∈ (S \ P).filter (fun p : ℕ => ¬ ¬ ∀ s, eulerFactor α β α' β' p s = 1),
      eulerFactor α β α' β' p 1 = 1 := fun p hp => (not_not.1 (Finset.mem_filter.1 hp).2) 1
  have hsplit : partialEuler α β α' β' U 1 = (∏ p ∈ P, eulerFactor α β α' β' p 1) *
      ∏ p ∈ A, eulerFactor α β α' β' p 1 := by
    unfold partialEuler
    rw [← Finset.prod_sdiff hPS, mul_comm, ← Finset.prod_filter_mul_prod_filter_not (S \ P)
      (fun p : ℕ => ¬ ∀ s, eulerFactor α β α' β' p s = 1), Finset.prod_eq_one hrest1, mul_one]
  have hα₂ : 0 ≤ ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2 := sq_nonneg _
  have hV0 : 0 ≤ V ^ (-(1 / 2 : ℝ)) := by positivity
  have hV1 : V ^ (-(1 / 2 : ℝ)) ≤ 1 := (Real.rpow_lt_one_of_one_lt_of_neg hV (by norm_num)).le
  have hAbound : ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2 ≤
      ‖∏ p ∈ A, eulerFactor α β α' β' p 1‖ := by
    rcases Finset.card_le_one_iff_subset_singleton.1 hA with ⟨p₀, hp₀⟩
    rcases Finset.subset_singleton_iff.1 hp₀ with h | h
    · rw [h, Finset.prod_empty, norm_one]
      calc ((1 - V ^ (-(1 / 2 : ℝ))) / (1 + V ^ (-(1 / 2 : ℝ)))) ^ 2 ≤ ((1 - 0) / (1 + 0)) ^ 2 :=
            sq_ratio_anti le_rfl hV0 hV1
        _ = 1 := by norm_num
    · have hmem : p₀ ∈ A := by rw [h]; exact Finset.mem_singleton_self p₀
      simp only [A, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Nat.lt_ceil] at hmem
      have hpp := hmem.1.1.2
      have hVp : V ≤ (p₀ : ℝ) := (hrest p₀ hpp hmem.1.1.1 hmem.1.2).resolve_right hmem.2
      rw [h, Finset.prod_singleton]
      refine le_trans ?_ (norm_eulerFactor_one_ge hC2 hpp)
      have hp1 : (1 : ℝ) < p₀ := by exact_mod_cast hpp.one_lt
      exact sq_ratio_anti (by positivity)
        (Real.rpow_le_rpow_of_nonpos (by linarith) hVp (by norm_num)) hV1
  rw [hsplit, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right hAbound
    (Finset.prod_nonneg fun p _ => norm_nonneg (eulerFactor α β α' β' p 1)) |>.trans_eq
      (mul_comm _ _)

end OesterleFundamentalIdentity
end MetaMathlibExt
