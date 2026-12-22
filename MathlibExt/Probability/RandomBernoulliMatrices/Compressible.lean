/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Tensorization
public import MathlibExt.Probability.RandomBernoulliMatrices.OpNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Compressible vectors

Proposition 3.6 of the paper: an `m × (m + 1)` Bernoulli matrix shifted by `s J` maps no
compressible vector to a short vector, outside an event of probability `(1 - p + ε)^(m + 1)`.

Proof. Write `B + s J = (B - p J) + (s + p) J`. On the event that `B - p J` has operator norm
`O(√n)` (`bernProb_opNorm_le`), a unit vector with `|(s + p) ∑ i, x i|` large has a long image,
so only boundedly many slabs `⌊(s + p) (∑ i, x i) / w⌋ = ℓ` matter. Each slab of the compressible
vectors has a net with at most `C^(δ n)` points, built from nets of the coordinate subspaces of
dimension at most `δ n` (`exists_net`); two points of one slab have nearly equal `(s + p) ∑ x i`,
so the net controls both parts of the matrix. Each net point is handled by
`bernProb_shifted_image_small_le`, and the parameters are chosen so that the union bound is at
most `(1 - p + ε)^(m + 1)` for large `m`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- `(C / x) ^ x` is arbitrarily close to `1` for small `x > 0`. -/
private lemma exists_rpow_div_le {C η : ℝ} (hC : 0 < C) (hη : 1 < η) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 / 2 ∧ (C / x) ^ x ≤ η := by
  set g : ℝ → ℝ := fun x => x * Real.log C - x * Real.log x with hg_def
  have hg : Continuous g := by
    exact ((continuous_id'.mul continuous_const).sub Real.continuous_mul_log :)
  have hlog : 0 < Real.log η := Real.log_pos hη
  have hev : ∀ᶠ y in nhds (0 : ℝ), g y < Real.log η := by
    have h0 : g 0 = 0 := by simp [hg_def]
    exact hg.continuousAt.eventually (gt_mem_nhds (show g 0 < Real.log η by rw [h0]; exact hlog))
  obtain ⟨ρ, hρ, hρg⟩ := Metric.eventually_nhds_iff.mp hev
  set x := min (ρ / 2) (1 / 2) with hx_def
  have hx₀ : 0 < x := by positivity
  have hx₁ : x ≤ 1 / 2 := min_le_right _ _
  have hxρ : dist x 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨x, hx₀, hx₁, ?_⟩
  rw [Real.rpow_def_of_pos (div_pos hC hx₀), Real.log_div hC.ne' hx₀.ne']
  calc Real.exp ((Real.log C - Real.log x) * x) = Real.exp (g x) := by
        rw [hg_def]; ring_nf
    _ ≤ Real.exp (Real.log η) := Real.exp_le_exp.mpr (hρg hxρ).le
    _ = η := Real.exp_log (by linarith)

/-- The number of subsets of `Fin n` with at most `δ n` elements is at most `(e / δ) ^ (δ n)`. -/
private lemma card_small_finsets_le (n : ℕ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (((univ : Finset (Finset (Fin n))).filter (fun I => (I.card : ℝ) ≤ δ * n)).card : ℝ) ≤
      (Real.exp 1 / δ) ^ (δ * n) := by
  set 𝓘 := (univ : Finset (Finset (Fin n))).filter (fun I => (I.card : ℝ) ≤ δ * n)
  have hpos : 0 < δ ^ (-(δ * n)) := Real.rpow_pos_of_pos hδ₀ _
  calc (𝓘.card : ℝ) = ∑ _I ∈ 𝓘, (1 : ℝ) := by simp
    _ ≤ ∑ I ∈ 𝓘, δ ^ I.card * δ ^ (-(δ * n)) := by
        refine Finset.sum_le_sum fun I hI => ?_
        have hI' : (I.card : ℝ) ≤ δ * n := (Finset.mem_filter.mp hI).2
        have h1 : δ ^ (δ * n) ≤ δ ^ I.card := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hδ₀ hδ₁ hI'
        rw [Real.rpow_neg hδ₀.le]
        have h2 : 0 < δ ^ (δ * n) := Real.rpow_pos_of_pos hδ₀ _
        rw [le_mul_inv_iff₀ h2, one_mul]
        exact h1
    _ ≤ ∑ I : Finset (Fin n), δ ^ I.card * δ ^ (-(δ * n)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun I _ _ => mul_nonneg (pow_nonneg hδ₀.le _) hpos.le)
    _ = (δ + 1) ^ n * δ ^ (-(δ * n)) := by
        rw [← Finset.sum_mul]
        congr 1
        have := Fintype.sum_pow_mul_eq_add_pow (Fin n) δ (1 : ℝ)
        simpa using this
    _ ≤ Real.exp δ ^ n * δ ^ (-(δ * n)) := by
        gcongr
        linarith [Real.add_one_le_exp δ]
    _ = (Real.exp 1 / δ) ^ (δ * n) := by
        rw [Real.div_rpow (Real.exp_pos 1).le hδ₀.le, Real.exp_one_rpow, Real.rpow_neg hδ₀.le,
          ← Real.exp_nat_mul, div_eq_mul_inv]
        ring_nf

/-- Replacing the points of a net by points of the covered set doubles the radius. -/
private lemma exists_net_subset {E : Type*} [NormedAddCommGroup E] (W : Finset E) (S : Set E)
    {r : ℝ} (hW : ∀ x ∈ S, ∃ w ∈ W, ‖x - w‖ ≤ r) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ F.card ≤ W.card ∧ ∀ x ∈ S, ∃ y ∈ F, ‖x - y‖ ≤ 2 * r := by
  classical
  let P : E → Prop := fun w => ∃ x ∈ S, ‖x - w‖ ≤ r
  let f : E → E := fun w => if h : P w then h.choose else w
  have hf : ∀ w, P w → f w ∈ S ∧ ‖f w - w‖ ≤ r := by
    intro w h
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨(W.filter P).image f, ?_, (Finset.card_image_le).trans (Finset.card_filter_le _ _), ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact (hf w (Finset.mem_filter.mp hw).2).1
  · intro x hx
    obtain ⟨w, hw, hxw⟩ := hW x hx
    have hPw : P w := ⟨x, hx, hxw⟩
    refine ⟨f w, Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hPw⟩, rfl⟩, ?_⟩
    calc ‖x - f w‖ ≤ ‖x - w‖ + ‖f w - w‖ := by
          rw [← norm_neg (f w - w)]
          convert norm_add_le (x - w) (-(f w - w)) using 2; abel
      _ ≤ 2 * r := by linarith [(hf w hPw).2]

/-- A `θ`-net of the vectors of norm at most `2` with at most `δ n` nonzero coordinates. -/
private lemma exists_sparse_net (n : ℕ) {δ θ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hθ : 0 < θ) :
    ∃ W : Finset (EuclideanSpace ℝ (Fin n)),
      (W.card : ℝ) ≤ (Real.exp 1 * (1 + 2 * 2 / θ) / δ) ^ (δ * n) ∧
      ∀ z : EuclideanSpace ℝ (Fin n), ({i | z i ≠ 0}.ncard : ℝ) ≤ δ * n → ‖z‖ ≤ 2 →
        ∃ w ∈ W, ‖z - w‖ ≤ θ := by
  classical
  set 𝓘 := (univ : Finset (Finset (Fin n))).filter (fun I => (I.card : ℝ) ≤ δ * n)
  set B : ℝ := 1 + 2 * 2 / θ with hB_def
  have hB : 1 ≤ B := by rw [hB_def]; have : 0 < 2 * 2 / θ := by positivity
                        linarith
  let V : Finset (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun I =>
    Submodule.span ℝ ((I.image fun i => EuclideanSpace.single i (1 : ℝ)) : Set _)
  have hnet : ∀ I : Finset (Fin n), ∃ F : Finset (EuclideanSpace ℝ (Fin n)),
      (F : Set _) ⊆ {z | z ∈ V I ∧ ‖z‖ ≤ 2} ∧
      (F.card : ℝ) ≤ (1 + 2 * 2 / θ) ^ Module.finrank ℝ (V I) ∧
      ∀ x ∈ {z | z ∈ V I ∧ ‖z‖ ≤ 2}, ∃ y ∈ F, ‖x - y‖ ≤ θ := fun I =>
    exists_net (V I) (S := {z | z ∈ V I ∧ ‖z‖ ≤ 2}) (fun _ hz => hz.1) (by norm_num)
      (fun _ hz => hz.2) hθ
  choose F _ hFcard hFnet using hnet
  refine ⟨𝓘.biUnion F, ?_, ?_⟩
  · have hcard : ∀ I ∈ 𝓘, ((F I).card : ℝ) ≤ B ^ (δ * n) := by
      intro I hI
      have hI' : (I.card : ℝ) ≤ δ * n := (Finset.mem_filter.mp hI).2
      have hrank : Module.finrank ℝ (V I) ≤ I.card :=
        (finrank_span_finset_le_card _).trans Finset.card_image_le
      calc ((F I).card : ℝ) ≤ B ^ Module.finrank ℝ (V I) := hFcard I
        _ ≤ B ^ I.card := pow_le_pow_right₀ hB hrank
        _ = B ^ (I.card : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ B ^ (δ * n) := Real.rpow_le_rpow_of_exponent_le hB hI'
    calc ((𝓘.biUnion F).card : ℝ) ≤ ∑ I ∈ 𝓘, ((F I).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _I ∈ 𝓘, B ^ (δ * n) := Finset.sum_le_sum hcard
      _ = 𝓘.card * B ^ (δ * n) := by simp
      _ ≤ (Real.exp 1 / δ) ^ (δ * n) * B ^ (δ * n) := by
          gcongr
          exact card_small_finsets_le n hδ₀ hδ₁
      _ = (Real.exp 1 * B / δ) ^ (δ * n) := by
          rw [← Real.mul_rpow (by positivity) (by linarith), div_mul_eq_mul_div]
  · intro z hz hz2
    set I := (univ : Finset (Fin n)).filter (fun i => z i ≠ 0)
    have hIset : {i | z i ≠ 0} = (I : Set (Fin n)) := by ext i; simp [I]
    have hI : I ∈ 𝓘 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← Set.ncard_coe_finset, ← hIset]
      exact hz
    have hzV : z ∈ V I := by
      have hsum : z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) := by
        have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
        simpa using this.symm
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : z i = 0
      · rw [hi, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simp [I, hi]))
    obtain ⟨w, hw, hzw⟩ := hFnet I z ⟨hzV, hz2⟩
    exact ⟨w, Finset.mem_biUnion.mpr ⟨I, hI, hw⟩, hzw⟩

/-- The constant matrix `c J` maps `x` to the constant vector `c ∑ j, x j`. -/
private lemma norm_toEuclideanLin_constMat {m n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(constMat c : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin x‖ =
      |c * ∑ j, x j| * Real.sqrt m := by
  have hap : ∀ i, (constMat c : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin x i = c * ∑ j, x j := by
    intro i
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, constMat, Finset.mul_sum]
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have : ∀ i, ((constMat c : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin x).ofLp i =
      c * ∑ j, x j := hap
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs, mul_comm]

/-- `B + s J = (B - p J) + (s + p) J`. -/
private lemma shifted_toEuclideanLin {m n : ℕ} (b : Fin m × Fin n → Bool) (s p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (boolMat b + constMat s).toEuclideanLin x =
      (boolMat b - constMat p).toEuclideanLin x + (constMat (s + p)).toEuclideanLin x := by
  have : boolMat b + constMat s = (boolMat b - constMat p) + constMat (s + p) := by
    ext i j; simp [constMat]
  rw [this, map_add, LinearMap.add_apply]

/-- The arithmetic of the single-vector bound: `(e/ε)^(εm) b^(m - εm) ≤ q^m`. -/
private lemma rpow_single_bound {εt b₀ q₁ : ℝ} (hεt : 0 < εt) (hb₀ : 1 / 2 ≤ b₀)
    (hq : (2 * Real.exp 1 / εt) ^ εt ≤ q₁ / b₀) (m : ℕ) :
    (Real.exp 1 / εt) ^ (εt * m) * b₀ ^ ((m : ℝ) - εt * m) ≤ q₁ ^ m := by
  have hb0 : 0 < b₀ := by linarith
  have h1 : b₀ ^ ((m : ℝ) - εt * m) = b₀ ^ m * b₀⁻¹ ^ (εt * m) := by
    rw [Real.rpow_sub hb0, Real.rpow_natCast, Real.inv_rpow hb0.le, div_eq_mul_inv]
  have h2 : b₀⁻¹ ^ (εt * m) ≤ (2 : ℝ) ^ (εt * m) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [inv_le_comm₀ hb0 two_pos]
    linarith
  have h3 : (Real.exp 1 / εt) ^ (εt * m) * (2 : ℝ) ^ (εt * m) =
      ((2 * Real.exp 1 / εt) ^ εt) ^ m := by
    rw [← Real.mul_rpow (by positivity) (by norm_num), Real.rpow_mul (by positivity),
      Real.rpow_natCast]
    congr 2
    ring
  calc (Real.exp 1 / εt) ^ (εt * m) * b₀ ^ ((m : ℝ) - εt * m)
        = b₀ ^ m * ((Real.exp 1 / εt) ^ (εt * m) * b₀⁻¹ ^ (εt * m)) := by rw [h1]; ring
    _ ≤ b₀ ^ m * ((Real.exp 1 / εt) ^ (εt * m) * (2 : ℝ) ^ (εt * m)) := by gcongr
    _ = b₀ ^ m * ((2 * Real.exp 1 / εt) ^ εt) ^ m := by rw [h3]
    _ ≤ b₀ ^ m * (q₁ / b₀) ^ m := by gcongr
    _ = q₁ ^ m := by rw [div_pow]; field_simp

/-- **Proposition 3.6 of the paper.** For `0 < ε ≤ 1` and `0 < p ≤ 1/2` there are `m₀`, `γ > 0`
and `δ, ν ∈ (0, 1)` (with `δ ≤ 1/2`) such that for `m ≥ m₀` and every shift `s`, the probability
that `‖(B + s J) x‖ ≤ γ √(m + 1)` for some `(δ, ν)`-compressible unit vector `x`, where `B` is an
`m × (m + 1)` Bernoulli(`p`) matrix, is at most `(1 - p + ε)^(m + 1)`.

The hypothesis `ε ≤ 1` is the paper's; the proof does not use it, because the bound is trivial
once `1 - p + ε ≥ 1`. -/
theorem bernProb_comp_small_image_le {ε p : ℝ} (hε₀ : 0 < ε) (_hε₁ : ε ≤ 1) (hp₀ : 0 < p)
    (hp₁ : p ≤ 1 / 2) :
    ∃ m₀ : ℕ, ∃ γ : ℝ, 0 < γ ∧ ∃ δ ν : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ν ∧ ν < 1 ∧
      ∀ m : ℕ, m₀ ≤ m → ∀ s : ℝ,
        bernProb p {a : Fin m × Fin (m + 1) → Bool |
            HasSmallImage (boolMat a + constMat s) (Comp (m + 1) δ ν)
              (γ * Real.sqrt (m + 1))} ≤ (1 - p + ε) ^ (m + 1) := by
  classical
  by_cases ha1 : 1 ≤ 1 - p + ε
  · refine ⟨0, 1, one_pos, 1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
    intro m _ s
    exact (wProb_le_one (isCoinVec_const hp₀.le (by linarith)) _).trans (one_le_pow₀ ha1)
  replace ha1 := not_le.mp ha1
  obtain ⟨γ₀, hγ₀, h35⟩ := bernProb_shifted_image_small_le hp₀ hp₁ (show 0 < ε / 4 by positivity)
  obtain ⟨L, hL, hop⟩ := bernProb_opNorm_le hp₀ hp₁
  set a := 1 - p + ε with ha_def
  set b₀ := 1 - p + ε / 4 with hb₀_def
  set q₁ := 1 - p + ε / 2 with hq₁_def
  set q₂ := (q₁ + a) / 2 with hq₂_def
  have ha0 : 0 < a := by linarith
  have hb₀ : 1 / 2 ≤ b₀ := by linarith
  have hq₁ : 0 < q₁ := by linarith
  have hq₂ : 0 < q₂ := by linarith
  obtain ⟨εt, hεt₀, hεt₁, hεtC⟩ := exists_rpow_div_le (C := 2 * Real.exp 1) (η := q₁ / b₀)
    (by positivity) (by rw [one_lt_div (by linarith)]; linarith)
  set κ := γ₀ * Real.sqrt εt with hκ_def
  have hκ : 0 < κ := by positivity
  set θ := κ / (8 * L) with hθ_def
  have hθ : 0 < θ := by positivity
  have hLθ : L * θ = κ / 8 := by rw [hθ_def]; field_simp
  set ν := min (θ / 4) (1 / 2) with hν_def
  have hν4 : ν ≤ θ / 4 := min_le_left _ _
  have hν2 : ν ≤ 1 / 2 := min_le_right _ _
  set w := κ / 4 with hw_def
  have hw : 0 < w := by positivity
  set M₀ := Real.sqrt 2 * (κ / 8 + L) with hM₀_def
  set K : ℕ := ⌈M₀ / w⌉₊ with hK_def
  have hK : M₀ / w ≤ K := Nat.le_ceil _
  set B : ℝ := 1 + 2 * 2 / (θ / 4) with hB_def
  have hB : 0 < B := by positivity
  obtain ⟨δ, hδ₀, hδ₁, hδC⟩ := exists_rpow_div_le (C := Real.exp 1 * B) (η := q₂ / q₁)
    (by positivity) (by rw [one_lt_div hq₁]; linarith)
  set D : ℝ := (2 * K + 2) * (q₂ / q₁) with hD_def
  have hD : 0 < D := by positivity
  have hq2a : q₂ / a < 1 := by rw [div_lt_one ha0]; linarith
  have h2a : 1 / (2 * a) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (show 0 < a / (2 * D) by positivity) hq2a
  obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one ha0 h2a
  refine ⟨max 1 (max m₁ m₂), κ / 8, by positivity, δ, ν, hδ₀, by linarith, by positivity,
    hν2.trans_lt (by norm_num), ?_⟩
  intro m hm s
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hmm₁ : m₁ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hmm₂ : m₂ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hpv := isCoinVec_const (ι := Fin m × Fin (m + 1)) hp₀.le (by linarith : p ≤ 1)
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hsqn : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
  set st := s + p with hst_def
  -- the operator norm event
  set G : Set (Fin m × Fin (m + 1) → Bool) := {b | ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      ‖(boolMat b - constMat p).toEuclideanLin x‖ ≤ L * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖x‖}
    with hG_def
  have hGc : bernProb p Gᶜ ≤ (1 / 2) ^ (m + 1) := by
    have := hop m (m + 1) (by omega) (by omega)
    simp only [bernProb] at this ⊢
    rw [wProb_compl]
    linarith
  -- nets of the slabs
  obtain ⟨W, hWcard, hWnet⟩ :=
    exists_sparse_net (m + 1) hδ₀ (by linarith) (show 0 < θ / 4 by positivity)
  let lf : EuclideanSpace ℝ (Fin (m + 1)) → ℤ := fun x => ⌊st * (∑ i, x i) / w⌋
  let S : ℤ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun ℓ =>
    {x | x ∈ Comp (m + 1) δ ν ∧ lf x = ℓ}
  have hcover : ∀ ℓ, ∀ x ∈ S ℓ, ∃ y ∈ W, ‖x - y‖ ≤ ν + θ / 4 := by
    rintro ℓ x ⟨⟨hx1, z, hzc, hxz⟩, -⟩
    have hz2 : ‖z‖ ≤ 2 := by
      have : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by simpa using norm_sub_le x (x - z)
      linarith
    obtain ⟨y, hy, hzy⟩ := hWnet z hzc hz2
    refine ⟨y, hy, ?_⟩
    calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
      _ ≤ ν + θ / 4 := by linarith
  choose F hFS hFcard hFnet using fun ℓ => exists_net_subset W (S ℓ) (hcover ℓ)
  -- the single-vector events
  set E : EuclideanSpace ℝ (Fin (m + 1)) → Set (Fin m × Fin (m + 1) → Bool) := fun y =>
    {b | ‖(boolMat b + constMat s).toEuclideanLin y‖ ≤ γ₀ * Real.sqrt (εt * m)} with hE_def
  set Λ := Finset.Icc (-(K : ℤ) - 1) K with hΛ_def
  have hsub : {b : Fin m × Fin (m + 1) → Bool | HasSmallImage (boolMat b + constMat s)
      (Comp (m + 1) δ ν) (κ / 8 * Real.sqrt (m + 1))} ⊆ Gᶜ ∪ ⋃ ℓ ∈ Λ, ⋃ y ∈ F ℓ, E y := by
    rintro b ⟨x, hxC, hxA⟩
    by_cases hbG : b ∈ G
    swap
    · exact Or.inl hbG
    right
    have hG' : ∀ v, ‖(boolMat b - constMat p).toEuclideanLin v‖ ≤
        L * Real.sqrt ((m : ℝ) + 1) * ‖v‖ := by
      intro v
      have := hbG v
      push_cast at this
      exact this
    have hx1 : ‖x‖ = 1 := hxC.1
    have key : ∀ (P Q : EuclideanSpace ℝ (Fin m)), ‖Q‖ ≤ ‖P + Q‖ + ‖P‖ := fun P Q => by
      simpa using norm_sub_le (P + Q) P
    set u := st * ∑ i, x i with hu_def
    have hu : |u| ≤ M₀ := by
      have hC := norm_toEuclideanLin_constMat (m := m) st x
      have h1 := key ((boolMat b - constMat p).toEuclideanLin x)
        ((constMat st : Matrix (Fin m) (Fin (m + 1)) ℝ).toEuclideanLin x)
      rw [← shifted_toEuclideanLin, hC] at h1
      have h2 := hG' x
      rw [hx1, mul_one] at h2
      have : |u| * Real.sqrt m ≤ M₀ * Real.sqrt m := by
        calc |u| * Real.sqrt m ≤ κ / 8 * Real.sqrt ((m : ℝ) + 1) +
              L * Real.sqrt ((m : ℝ) + 1) := by linarith
          _ = (κ / 8 + L) * Real.sqrt ((m : ℝ) + 1) := by ring
          _ ≤ (κ / 8 + L) * (Real.sqrt 2 * Real.sqrt m) := by gcongr
          _ = M₀ * Real.sqrt m := by rw [hM₀_def]; ring
      exact le_of_mul_le_mul_right this hsqm
    set ℓ := lf x with hℓ_def
    have hℓ : ℓ ∈ Λ := by
      have hu1 : u ≤ M₀ := (le_abs_self u).trans hu
      have hu2 : -M₀ ≤ u := by linarith [neg_abs_le u]
      have hlo : (ℓ : ℝ) ≤ u / w := Int.floor_le _
      have hhi : u / w - 1 < ℓ := Int.sub_one_lt_floor _
      have hd1 : u / w ≤ M₀ / w := div_le_div_of_nonneg_right hu1 hw.le
      have hd2 : -M₀ / w ≤ u / w := div_le_div_of_nonneg_right hu2 hw.le
      have hneg : -M₀ / w = -(M₀ / w) := neg_div _ _
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have : ((-(K : ℤ) - 1 : ℤ) : ℝ) < ℓ := by push_cast; linarith
        exact (Int.cast_lt.mp this).le
      · have : (ℓ : ℝ) ≤ ((K : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_le.mp this
    obtain ⟨y, hyF, hxy⟩ := hFnet ℓ x ⟨hxC, rfl⟩
    obtain ⟨⟨hy1, -⟩, hyℓ⟩ := hFS ℓ hyF
    have hxy' : ‖y - x‖ ≤ θ := by rw [norm_sub_rev]; linarith
    set v := st * ∑ i, y i with hv_def
    have hvu : |v - u| ≤ w := by
      have hy' := Int.floor_eq_iff.mp hyℓ
      have hx' := Int.floor_eq_iff.mp (show lf x = ℓ from rfl)
      rw [← hv_def] at hy'
      rw [← hu_def] at hx'
      have h1 : v / w - u / w < 1 := by linarith
      have h2 : u / w - v / w < 1 := by linarith
      rw [← sub_div, div_lt_one hw] at h1 h2
      rw [abs_le]
      constructor <;> linarith
    have hsum : st * ∑ i, (y - x) i = v - u := by
      rw [hv_def, hu_def, ← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    have hAyx := shifted_toEuclideanLin b s p (y - x)
    rw [← hst_def] at hAyx
    have hCyx := norm_toEuclideanLin_constMat (m := m) st (y - x)
    rw [hsum] at hCyx
    have hByx := hG' (y - x)
    have hAy : ‖(boolMat b + constMat s).toEuclideanLin y‖ ≤ γ₀ * Real.sqrt (εt * m) := by
      have e1 : (boolMat b + constMat s).toEuclideanLin y =
          (boolMat b + constMat s).toEuclideanLin x +
            (boolMat b + constMat s).toEuclideanLin (y - x) := by
        rw [map_sub]; abel
      have e2 : ‖(boolMat b + constMat s).toEuclideanLin (y - x)‖ ≤
          L * Real.sqrt ((m : ℝ) + 1) * θ + w * Real.sqrt m := by
        rw [hAyx]
        refine (norm_add_le _ _).trans ?_
        rw [hCyx]
        have : L * Real.sqrt ((m : ℝ) + 1) * ‖y - x‖ ≤ L * Real.sqrt ((m : ℝ) + 1) * θ := by
          gcongr
        have : |v - u| * Real.sqrt m ≤ w * Real.sqrt m := by gcongr
        linarith
      have hsq : γ₀ * Real.sqrt (εt * m) = κ * Real.sqrt m := by
        rw [Real.sqrt_mul hεt₀.le, hκ_def]; ring
      rw [e1, hsq]
      refine (norm_add_le _ _).trans ?_
      have hn : Real.sqrt ((m : ℝ) + 1) ≤ 3 / 2 * Real.sqrt m := by
        calc Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt m := hsqn
          _ ≤ 3 / 2 * Real.sqrt m := by gcongr
      have hLn : L * Real.sqrt ((m : ℝ) + 1) * θ = κ / 8 * Real.sqrt ((m : ℝ) + 1) := by
        rw [mul_right_comm, hLθ]
      rw [hLn] at e2
      have hκn : κ / 8 * Real.sqrt ((m : ℝ) + 1) ≤ κ / 8 * (3 / 2 * Real.sqrt m) := by gcongr
      rw [hw_def] at e2
      linarith [mul_pos hκ hsqm]
    simp only [Set.mem_iUnion]
    exact ⟨ℓ, hℓ, y, hyF, hAy⟩
  -- probability bounds
  have hEy : ∀ ℓ, ∀ y ∈ F ℓ, bernProb p (E y) ≤ q₁ ^ m := by
    intro ℓ y hy
    have hy1 : ‖y‖ = 1 := (hFS ℓ hy).1.1
    exact (h35 εt hεt₀ (by linarith) m (m + 1) s y hy1).trans
      (rpow_single_bound hεt₀ hb₀ hεtC m)
  have hWc : (W.card : ℝ) ≤ (q₂ / q₁) ^ (m + 1) := by
    refine hWcard.trans ?_
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) hδC _
  have hΛ : (Λ.card : ℝ) = 2 * K + 2 := by
    have : Λ.card = 2 * K + 2 := by rw [hΛ_def, Int.card_Icc]; omega
    exact_mod_cast this
  have hfin1 : D * q₂ ^ m ≤ a / 2 * a ^ m := by
    have h := (pow_le_pow_of_le_one (by positivity) hq2a.le hmm₁).trans hm₁.le
    have e : q₂ ^ m = (q₂ / a) ^ m * a ^ m := by rw [← mul_pow, div_mul_cancel₀ _ ha0.ne']
    rw [e]
    calc D * ((q₂ / a) ^ m * a ^ m) ≤ D * (a / (2 * D) * a ^ m) := by gcongr
      _ = a / 2 * a ^ m := by field_simp
  have hfin2 : (1 / 2 : ℝ) ^ (m + 1) ≤ a / 2 * a ^ m := by
    have h := (pow_le_pow_of_le_one (by positivity) h2a.le hmm₂).trans hm₂.le
    have e : (1 / 2 : ℝ) ^ (m + 1) = 1 / 2 * ((1 / (2 * a)) ^ m * a ^ m) := by
      rw [← mul_pow, show 1 / (2 * a) * a = 1 / 2 by field_simp, pow_succ]; ring
    rw [e]
    calc 1 / 2 * ((1 / (2 * a)) ^ m * a ^ m) ≤ 1 / 2 * (a * a ^ m) := by gcongr
      _ = a / 2 * a ^ m := by ring
  calc bernProb p {b : Fin m × Fin (m + 1) → Bool | HasSmallImage (boolMat b + constMat s)
          (Comp (m + 1) δ ν) (κ / 8 * Real.sqrt (m + 1))}
        ≤ bernProb p (Gᶜ ∪ ⋃ ℓ ∈ Λ, ⋃ y ∈ F ℓ, E y) := wProb_mono hpv hsub
    _ ≤ bernProb p Gᶜ + bernProb p (⋃ ℓ ∈ Λ, ⋃ y ∈ F ℓ, E y) := wProb_union_le hpv _ _
    _ ≤ (1 / 2) ^ (m + 1) + ∑ ℓ ∈ Λ, bernProb p (⋃ y ∈ F ℓ, E y) := by
        gcongr
        exact wProb_biUnion_le hpv _ _
    _ ≤ (1 / 2) ^ (m + 1) + ∑ ℓ ∈ Λ, ∑ y ∈ F ℓ, bernProb p (E y) := by
        gcongr with ℓ hℓ
        exact wProb_biUnion_le hpv _ _
    _ ≤ (1 / 2) ^ (m + 1) + ∑ _ℓ ∈ Λ, (W.card : ℝ) * q₁ ^ m := by
        gcongr with ℓ hℓ
        calc ∑ y ∈ F ℓ, bernProb p (E y) ≤ ∑ _y ∈ F ℓ, q₁ ^ m := Finset.sum_le_sum (hEy ℓ)
          _ = (F ℓ).card * q₁ ^ m := by simp
          _ ≤ W.card * q₁ ^ m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard ℓ) (by positivity)
    _ = (1 / 2) ^ (m + 1) + (2 * K + 2) * W.card * q₁ ^ m := by
        rw [Finset.sum_const, nsmul_eq_mul, hΛ]; ring
    _ ≤ (1 / 2) ^ (m + 1) + (2 * K + 2) * (q₂ / q₁) ^ (m + 1) * q₁ ^ m := by gcongr
    _ = (1 / 2) ^ (m + 1) + D * q₂ ^ m := by
        have e : (q₂ / q₁) ^ (m + 1) * q₁ ^ m = q₂ / q₁ * q₂ ^ m := by
          rw [pow_succ, mul_comm _ (q₂ / q₁), mul_assoc, ← mul_pow, div_mul_cancel₀ _ hq₁.ne']
        rw [hD_def, mul_assoc _ ((q₂ / q₁) ^ (m + 1)), e]; ring
    _ ≤ a ^ (m + 1) := by linarith [pow_succ' a m]

end MathlibExt.Probability.RandomBernoulliMatrices
