/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowth.LipschitzHarmonicExistsL2
public import MathlibExt.GroupTheory.GroupGrowth

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Almost invariant vectors from polynomial growth

Let `P` be a finite generating family of a group `G` of polynomial growth, and let `M` be the
averaging operator of the simple random walk on `ℓ²(G)`. Since the balls `B(n)` of the word metric
grow polynomially, `|B(m + 2)| ≤ (1 + η) |B(m)|` for some radius `m`, whatever `η > 0`. The
normalized indicator function `F` of the ball `B(m + 1)` is then almost invariant:
`F - M F` vanishes off the sphere `B(m + 2) \ B(m)` and is bounded by `|B(m + 1)|^{-1/2}`, so
`‖F - M F‖² ≤ η`. This is the Følner property of groups of polynomial growth, in the form used
in T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010, §2.

## Main results

* `RandomWalk.exists_growth_add_two_le_of_hasPolynomialGrowth`: for every `η > 0` some radius
  `m` has `γ(m + 2) ≤ (1 + η) γ(m)`.
* `RandomWalk.exists_norm_sub_avgOp_le`: for every `δ > 0` there is a unit vector `F ∈ ℓ²(G)`
  with `‖F - M F‖ ≤ δ`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk

open Group Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {G ι : Type*}

private theorem norm_sq_eq_tsum (u : L2 G) : ‖u‖ ^ 2 = ∑' y, u y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tsum_mul]
  simp [sq]

/-- A finitely supported function lies in `ℓ²(G)`. -/
private theorem memℓp_two_of_support_subset {f : G → ℝ} (s : Finset G)
    (hf : ∀ x ∉ s, f x = 0) :
    Memℓp f 2 := by
  refine memℓp_gen (summable_of_ne_finset_zero (s := s) fun x hx => ?_)
  simp [hf x hx]

/-- A function on `G` with finite support, as an element of `ℓ²(G)`. -/
private noncomputable def finsuppL2 (f : G → ℝ) (s : Finset G) (hf : ∀ x ∉ s, f x = 0) :
    L2 G :=
  ⟨f, memℓp_two_of_support_subset s hf⟩

@[simp]
private theorem finsuppL2_apply (f : G → ℝ) (s : Finset G) (hf : ∀ x ∉ s, f x = 0)
    (x : G) :
    finsuppL2 f s hf x = f x :=
  rfl

private theorem norm_sq_eq_sum_of_support_subset (u : L2 G) (s : Finset G)
    (hu : ∀ x ∉ s, u x = 0) :
    ‖u‖ ^ 2 = ∑ x ∈ s, u x ^ 2 := by
  rw [norm_sq_eq_tsum, tsum_eq_sum]
  intro x hx
  simp [hu x hx]

variable [Group G]

/-- Polynomial growth forces the balls to grow slowly at some radius: for every `η > 0` there is
`m` with `γ(m + 2) ≤ (1 + η) γ(m)`. -/
theorem exists_growth_add_two_le_of_hasPolynomialGrowth {P : Generators G ι}
    (hP : P.HasPolynomialGrowth) {η : ℝ} (hη : 0 < η) :
    ∃ m, (P.growth (m + 2) : ℝ) ≤ (1 + η) * P.growth m := by
  by_contra h
  push Not at h
  obtain ⟨C, d, hC⟩ := hP.2
  have hexp : ∀ j : ℕ, (1 + η) ^ j ≤ (P.growth (2 * j) : ℝ) := by
    intro j
    induction j with
    | zero => simp [Group.Generators.growth_zero]
    | succ j ih =>
      have := h (2 * j)
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_succ]
      nlinarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (show 1 < 1 + η by linarith)
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (C * 3 ^ d + 1) by positivity))
  obtain ⟨j, hj⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨hj, hj1⟩ := hj
  have hpow : (0 : ℝ) < (1 + η) ^ j := by positivity
  rw [div_lt_iff₀ hpow] at hj
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h1 : ((2 * j + 1 : ℕ) : ℝ) ^ d ≤ 3 ^ d * (j : ℝ) ^ d := by
    rw [← mul_pow]
    gcongr
    push_cast
    linarith
  have h2 : (P.growth (2 * j) : ℝ) ≤ C * ((2 * j + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hC (2 * j)
  have h3 := (hexp j).trans h2
  have hjd : (0 : ℝ) ≤ (j : ℝ) ^ d := by positivity
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have h4 : (1 + η) ^ j ≤ (C * 3 ^ d) * (j : ℝ) ^ d := by nlinarith
  have h5 : (j : ℝ) ^ d * (C * 3 ^ d + 1) < (1 + η) ^ j := by
    have := hj
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at this
    linarith
  nlinarith


private theorem wordLength_mul_letter_le (P : Generators G ι) (x : G) (s : ι × Bool) :
    P.wordLength (x * letter P s) ≤ P.wordLength x + 1 :=
  (P.wordLength_mul_le _ _).trans (by have := wordLength_letter_le P s; omega)

private theorem wordLength_le_mul_letter (P : Generators G ι) (x : G) (s : ι × Bool) :
    P.wordLength x ≤ P.wordLength (x * letter P s) + 1 := by
  have h := P.wordLength_mul_le (x * letter P s) (letter P s)⁻¹
  rw [mul_inv_cancel_right, Generators.wordLength_inv] at h
  have := wordLength_letter_le P s
  omega

/-- The ball of radius `n` of a generating family whose balls are finite, as a `Finset`. -/
private noncomputable def ballFinset (P : Generators G ι)
    (hP : ∀ n, Finite {g : G // P.wordLength g ≤ n}) (n : ℕ) : Finset G :=
  (Set.finite_coe_iff.mp (hP n) : {g : G | P.wordLength g ≤ n}.Finite).toFinset

private theorem mem_ballFinset {P : Generators G ι}
    {hP : ∀ n, Finite {g : G // P.wordLength g ≤ n}}
    {n : ℕ} {x : G} : x ∈ ballFinset P hP n ↔ P.wordLength x ≤ n := by
  simp [ballFinset]

private theorem card_ballFinset (P : Generators G ι)
    (hP : ∀ n, Finite {g : G // P.wordLength g ≤ n})
    (n : ℕ) : (ballFinset P hP n).card = P.growth n :=
  (Nat.card_eq_card_finite_toFinset _).symm

private theorem ballFinset_mono (P : Generators G ι)
    (hP : ∀ n, Finite {g : G // P.wordLength g ≤ n})
    {m n : ℕ} (hmn : m ≤ n) : ballFinset P hP m ⊆ ballFinset P hP n := fun x hx => by
  rw [mem_ballFinset] at hx ⊢
  omega

/-- **Almost invariant vectors.** If a nonempty finite generating family `P` has polynomial
growth, then for every `δ > 0` there is a unit vector `F ∈ ℓ²(G)` (a normalized indicator
function of a ball) with `‖F - M F‖ ≤ δ`, where `M` is the averaging operator of `P`. -/
theorem exists_norm_sub_avgOp_le [Fintype ι] [Nonempty ι] {P : Generators G ι}
    (hP : P.HasPolynomialGrowth) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : L2 G, ‖F‖ = 1 ∧ ‖F - avgOp P F‖ ≤ δ := by
  classical
  obtain ⟨m, hm⟩ := exists_growth_add_two_le_of_hasPolynomialGrowth hP (pow_pos hδ 2)
  set B := ballFinset P hP.1 with hB
  have hγ : ∀ n, (0 : ℝ) < P.growth n := fun n => by
    exact_mod_cast Group.Generators.HasPolynomialGrowth.growth_pos P hP n
  have hγmono : (P.growth m : ℝ) ≤ P.growth (m + 1) := by
    rw [← card_ballFinset P hP.1, ← card_ballFinset P hP.1]
    exact_mod_cast Finset.card_le_card (ballFinset_mono P hP.1 (Nat.le_succ m))
  set c : ℝ := (Real.sqrt (P.growth (m + 1)))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = (P.growth (m + 1) : ℝ)⁻¹ := by
    rw [hc, inv_pow, Real.sq_sqrt (hγ _).le]
  set f : G → ℝ := fun x => if x ∈ B (m + 1) then c else 0 with hfdef
  have hf : ∀ x ∉ B (m + 1), f x = 0 := fun x hx => by simp [hfdef, hx]
  have hf0 : ∀ x, 0 ≤ f x := fun x => by simp only [hfdef]; split_ifs <;> simp [hc0]
  have hfc : ∀ x, f x ≤ c := fun x => by simp only [hfdef]; split_ifs <;> simp [hc0]
  set F := finsuppL2 f (B (m + 1)) hf
  have hk : (0 : ℝ) < Fintype.card (ι × Bool) := by exact_mod_cast Fintype.card_pos
  refine ⟨F, ?_, ?_⟩
  · have h := norm_sq_eq_sum_of_support_subset F (B (m + 1)) hf
    have hsum : ∑ x ∈ B (m + 1), F x ^ 2 = 1 := by
      have hx2 : ∀ x ∈ B (m + 1), F x ^ 2 = c ^ 2 := fun x hx => by
        simp [F, hfdef, hx]
      rw [Finset.sum_congr rfl hx2, Finset.sum_const, nsmul_eq_mul, card_ballFinset, hc2,
        mul_inv_cancel₀ (hγ _).ne']
    rw [hsum] at h
    have := norm_nonneg F
    nlinarith
  · set v := F - avgOp P F with hv
    have hvx : ∀ x, v x = f x - (Fintype.card (ι × Bool) : ℝ)⁻¹ *
        ∑ s : ι × Bool, f (x * letter P s) := fun x => by
      rw [hv, lp.coeFn_sub, Pi.sub_apply, avgOp_apply]
      rfl
    have hv_out : ∀ x ∉ B (m + 2), v x = 0 := by
      intro x hx
      rw [mem_ballFinset, not_le] at hx
      rw [hvx, hf x (by rw [mem_ballFinset]; omega)]
      rw [Finset.sum_eq_zero fun s _ => hf _ (by
        rw [mem_ballFinset]; have := wordLength_le_mul_letter P x s; omega)]
      simp
    have hv_in : ∀ x ∈ B m, v x = 0 := by
      intro x hx
      rw [mem_ballFinset] at hx
      rw [hvx]
      have hx' : x ∈ B (m + 1) := by rw [mem_ballFinset]; omega
      have h1 : f x = c := by simp [hfdef, hx']
      have h2 : ∀ s, f (x * letter P s) = c := fun s => by
        have hs : x * letter P s ∈ B (m + 1) := by
          rw [mem_ballFinset]; have := wordLength_mul_letter_le P x s; omega
        simp [hfdef, hs]
      simp only [h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    have hv_le : ∀ x, v x ^ 2 ≤ c ^ 2 := by
      intro x
      have hs0 : 0 ≤ ∑ s : ι × Bool, f (x * letter P s) :=
        Finset.sum_nonneg fun s _ => hf0 _
      have hs1 : ∑ s : ι × Bool, f (x * letter P s) ≤ Fintype.card (ι × Bool) * c := by
        have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hfc (x * letter P s)
        simpa using this
      have ha0 : 0 ≤ (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, f (x * letter P s) := by
        positivity
      have ha1 : (Fintype.card (ι × Bool) : ℝ)⁻¹ * ∑ s : ι × Bool, f (x * letter P s) ≤ c := by
        rw [inv_mul_le_iff₀ hk]; exact hs1
      rw [hvx]
      have := hf0 x
      have := hfc x
      exact sq_le_sq' (by linarith) (by linarith)
    have hnorm : ‖v‖ ^ 2 ≤ δ ^ 2 := by
      rw [norm_sq_eq_sum_of_support_subset v (B (m + 2)) hv_out]
      calc ∑ x ∈ B (m + 2), v x ^ 2
          ≤ ∑ x ∈ B (m + 2), (c ^ 2 - if x ∈ B m then c ^ 2 else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            split_ifs with hx
            · rw [hv_in x hx]; simp
            · simpa using hv_le x
        _ = c ^ 2 * (P.growth (m + 2) - P.growth m) := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const,
              Finset.inter_eq_right.mpr (ballFinset_mono P hP.1 (by omega)), nsmul_eq_mul,
              nsmul_eq_mul, card_ballFinset, card_ballFinset]
            ring
        _ ≤ δ ^ 2 := by
            rw [hc2, inv_mul_le_iff₀ (hγ _)]
            nlinarith [sq_nonneg δ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg v) hδ.le (by norm_num)).mp hnorm

end MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk
