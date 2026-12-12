/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Transfer
public import MathlibExt.Probability.BerryEsseen
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Anticoncentration of a single Bernoulli row

* `exists_levyConc_le_one_sub`: for unit `x`, `levyConc p x r ≤ 1 - p + ε` with `r = r(p, ε)`
  (the estimate inside the proof of Lemma 3.5 of the paper).

The proof splits on the largest coordinate of `x`. If some `|x k|` is at least a threshold
`ρ > 2 r`, the two values of the summand `b k * x k` are more than `2 r` apart, so a ball of
radius `r` catches at most one of them; conditioning on the other coordinates gives the bound
`max p (1 - p) = 1 - p`. If every coordinate is small, the Berry–Esseen theorem with explicit
constant (`berry_esseen_finsetSum_gaussian`), applied on a product of two-point measures and
transported to the finite model by `measureReal_eq_bernProb`, bounds the small-ball probability
by the Gaussian mass of an interval plus `84 ρ / σ`, which is at most `1 / 2`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open MeasureTheory ProbabilityTheory

/-! ### One large coordinate -/

/-- A single Bernoulli summand `b * y` with `|y| > 2 r` lies in a ball of radius `r` with
probability at most `max p (1 - p)`. -/
private theorem smallBall_unique_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (p : ℝ) (y : ι → ℝ) (c : ℝ) {r : ℝ} (hr : 2 * r < |y default|) :
    smallBall p y c r ≤ max p (1 - p) := by
  unfold smallBall bernProb wProb
  rw [← (Equiv.funUnique ι Bool).symm.sum_comp]
  simp only [Fintype.sum_bool, Set.indicator, Set.mem_ofPred_eq, bsum, wWeight,
    Equiv.funUnique_symm_apply, Fintype.sum_unique, Fintype.prod_unique, uniqueElim_const,
    ite_true, Bool.false_eq_true, ite_false, zero_sub, abs_neg]
  have hmax : (0 : ℝ) ≤ max p (1 - p) := by
    rcases le_total p (1 / 2) with h | h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  split_ifs with h₁ h₂ h₂
  · exfalso
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    have : |y default| ≤ 2 * r := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · simp
  · simp
  · simpa using hmax

/-- If some coordinate satisfies `|x k| > 2 r`, then `levyConc p x r ≤ 1 - p` for `p ≤ 1 / 2`:
condition on all coordinates but `k`. -/
private theorem levyConc_le_of_two_mul_lt_abs {n : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1 / 2)
    (x : Fin n → ℝ) (k : Fin n) {r : ℝ} (hr : 2 * r < |x k|) :
    levyConc p x r ≤ 1 - p := by
  refine (levyConc_le_levyConc_subtype hp₀ (by linarith) x {k} r).trans
    (levyConc_le_of_forall fun c => ?_)
  refine (smallBall_unique_le p (fun i : ({k} : Finset (Fin n)) => x i) c ?_).trans
    (max_le (by linarith) le_rfl)
  exact hr

/-! ### All coordinates small -/

/-- The indicator of the value `1` on the reals. -/
private noncomputable def oneInd (t : ℝ) : ℝ := if t = 1 then 1 else 0

private theorem measurable_oneInd : Measurable oneInd :=
  Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const

/-- The standard Gaussian mass of `(a, b]` is at most `b - a`. -/
private theorem gaussianReal_Iic_sub_le {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Iic b) - (gaussianReal 0 1).real (Set.Iic a) ≤ b - a := by
  have hsplit : (gaussianReal 0 1).real (Set.Iic b) =
      (gaussianReal 0 1).real (Set.Iic a) + (gaussianReal 0 1).real (Set.Ioc a b) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab]
    exact measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  have hpdf : ∀ t, gaussianPDFReal 0 1 t ≤ 1 := by
    intro t
    rw [gaussianPDFReal]
    have h1 : (1 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
      rw [NNReal.coe_one, mul_one]
      exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    have h2 : Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [NNReal.coe_one]; nlinarith [sq_nonneg t])
    calc (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
          Real.exp (-(t - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
        ≤ 1 * 1 := mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hIoc : (gaussianReal 0 1).real (Set.Ioc a b) ≤ b - a := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun t _ => gaussianPDFReal_nonneg 0 1 t)]
    calc ∫ t in Set.Ioc a b, gaussianPDFReal 0 1 t
        ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
          setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
            (integrableOn_const (by simp)) hpdf
      _ = b - a := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, mul_one]
  linarith

/-- `|u| ^ 3 ≤ K u ^ 2` when `|u| ≤ K`. -/
private theorem abs_pow_three_le {u K : ℝ} (h : |u| ≤ K) : |u| ^ 3 ≤ K * u ^ 2 := by
  have : |u| ^ 3 = |u| * u ^ 2 := by rw [← sq_abs u]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg u)

/-- **Small coordinates.** If `∑ x i ^ 2 = 1` and every `|x i| ≤ ρ`, then every small-ball
probability of radius `r` is at most `3 r / σ + 84 ρ / σ` with `σ = √(p (1 - p))`
(Berry–Esseen with constant `42`). -/
private theorem smallBall_le_of_abs_le {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (x : Fin n → ℝ) (hx : ∑ i, x i ^ 2 = 1) {ρ r : ℝ} (hρ : ∀ i, |x i| ≤ ρ) (hr : 0 < r)
    (c : ℝ) :
    smallBall p x c r ≤ 3 * r / √(p * (1 - p)) + 84 * (ρ / √(p * (1 - p))) := by
  set σ := √(p * (1 - p)) with hσdef
  have hpq : 0 < p * (1 - p) := mul_pos hp₀ (by linarith)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hpq
  have hσ2 : σ ^ 2 = p * (1 - p) := Real.sq_sqrt hpq.le
  have hne : Nonempty (Fin n) := by
    rcases n with _ | n
    · simp at hx
    · exact ⟨0⟩
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ (Classical.arbitrary _))
  -- the probability space
  let p' : unitInterval := ⟨p, hp₀.le, by linarith⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => bernoulliMeasure (1 : ℝ) 0 p'
  -- transfer to the finite model
  let S : Set (Fin n → ℝ) := {u | |∑ i, oneInd (u i) * x i - c| ≤ r}
  have hindepN : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) => ω j) P :=
    iIndepFun_infinitePi (X := fun _ t => t) fun _ => measurable_id
  have htransfer := measureReal_eq_bernProb (X := fun (i : Fin n) (ω : ℕ → ℝ) => ω i)
    (one_ne_zero : (1 : ℝ) ≠ 0) (hindepN.precomp Fin.val_injective)
    (fun i => ⟨(measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval _ _⟩) S
  have hsb : smallBall p x c r = P.real {ω | |∑ i : Fin n, oneInd (ω i) * x i - c| ≤ r} := by
    refine Eq.trans ?_ htransfer.symm
    unfold smallBall
    congr 1
    ext v
    have key : ∀ i, oneInd (if v i then 1 else 0) * x i = if v i then x i else 0 := by
      intro i
      cases v i <;> simp [oneInd]
    simp only [Set.mem_ofPred_eq, S, bsum, key]
  rw [hsb]
  -- the normalized summands
  let y : ℕ → ℝ := fun j => if h : j < n then x ⟨j, h⟩ else 0
  have hy : ∀ i : Fin n, y i = x i := fun i => by simp [y, i.isLt]
  have hyρ : ∀ j, |y j / σ| ≤ ρ / σ := by
    intro j
    rw [abs_div, abs_of_pos hσ]
    gcongr
    by_cases h : j < n
    · simpa [y, h] using hρ ⟨j, h⟩
    · simpa [y, h] using hρ0
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun j ω => (oneInd (ω j) - p) * (y j / σ)
  have hξmeas : ∀ j, Measurable (ξ j) := fun j =>
    ((measurable_oneInd.comp (measurable_pi_apply j)).sub_const p).mul_const _
  have hξindep : iIndepFun ξ P :=
    iIndepFun_infinitePi (X := fun j t => (oneInd t - p) * (y j / σ))
      fun j => (measurable_oneInd.sub_const p).mul_const _
  have hcoord : ∀ (j : ℕ) (h : ℝ → ℝ), Measurable h →
      ∫ ω, h (ω j) ∂P = p * h 1 + (1 - p) * h 0 := by
    intro j h hh
    rw [← integral_map (measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval,
      integral_bernoulliMeasure]
    · simp [p', smul_eq_mul]
    · rw [Measure.infinitePi_map_eval]
      exact hh.aestronglyMeasurable
  have hone : oneInd 1 = 1 := by simp [oneInd]
  have hzero : oneInd 0 = 0 := by simp [oneInd]
  have hξbound : ∀ j ω, |ξ j ω| ≤ ρ / σ := by
    intro j ω
    have h1 : |oneInd (ω j) - p| ≤ 1 := by
      unfold oneInd
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    calc |ξ j ω| = |oneInd (ω j) - p| * |y j / σ| := abs_mul _ _
      _ ≤ 1 * (ρ / σ) := mul_le_mul h1 (hyρ j) (abs_nonneg _) zero_le_one
      _ = ρ / σ := one_mul _
  have hmem : ∀ j ∈ Finset.range n, MemLp (ξ j) 3 P := fun j _ =>
    MemLp.of_bound (hξmeas j).aestronglyMeasurable (ρ / σ)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hξbound j ω)
  have hmean : ∀ j ∈ Finset.range n, P[ξ j] = 0 := by
    intro j _
    have := hcoord j (fun t => (oneInd t - p) * (y j / σ))
      ((measurable_oneInd.sub_const p).mul_const _)
    rw [show P[ξ j] = ∫ ω, (fun t => (oneInd t - p) * (y j / σ)) (ω j) ∂P from rfl, this,
      hone, hzero]
    ring
  have hsq : ∀ j, P[fun ω => (ξ j ω) ^ 2] = p * (1 - p) * (y j / σ) ^ 2 := by
    intro j
    have := hcoord j (fun t => ((oneInd t - p) * (y j / σ)) ^ 2)
      (((measurable_oneInd.sub_const p).mul_const _).pow_const 2)
    rw [show P[fun ω => (ξ j ω) ^ 2] =
      ∫ ω, (fun t => ((oneInd t - p) * (y j / σ)) ^ 2) (ω j) ∂P from rfl, this, hone, hzero]
    ring
  have hvar : ∑ j ∈ Finset.range n, P[fun ω => (ξ j ω) ^ 2] = 1 := by
    simp_rw [hsq]
    rw [← Fin.sum_univ_eq_sum_range (fun j => p * (1 - p) * (y j / σ) ^ 2)]
    simp_rw [hy, div_pow, hσ2]
    have key : ∀ i, p * (1 - p) * (x i ^ 2 / (p * (1 - p))) = x i ^ 2 := fun i =>
      mul_div_cancel₀ _ hpq.ne'
    simp_rw [key]
    exact hx
  have hcube : ∀ j, P[fun ω => |ξ j ω| ^ 3] ≤ ρ / σ * P[fun ω => (ξ j ω) ^ 2] := by
    intro j
    have h3 := hcoord j (fun t => |(oneInd t - p) * (y j / σ)| ^ 3)
      ((((measurable_oneInd.sub_const p).mul_const _).abs).pow_const 3)
    have h2 := hcoord j (fun t => ((oneInd t - p) * (y j / σ)) ^ 2)
      (((measurable_oneInd.sub_const p).mul_const _).pow_const 2)
    rw [show P[fun ω => |ξ j ω| ^ 3] =
      ∫ ω, (fun t => |(oneInd t - p) * (y j / σ)| ^ 3) (ω j) ∂P from rfl, h3,
      show P[fun ω => (ξ j ω) ^ 2] =
      ∫ ω, (fun t => ((oneInd t - p) * (y j / σ)) ^ 2) (ω j) ∂P from rfl, h2]
    have b1 := abs_pow_three_le (u := (oneInd 1 - p) * (y j / σ)) (hξbound j (fun _ => 1))
    have b0 := abs_pow_three_le (u := (oneInd 0 - p) * (y j / σ)) (hξbound j (fun _ => 0))
    have hp1 : 0 ≤ 1 - p := by linarith
    nlinarith [mul_le_mul_of_nonneg_left b1 hp₀.le, mul_le_mul_of_nonneg_left b0 hp1]
  have hγ : 0 ≤ ρ / σ := div_nonneg hρ0 hσ.le
  have hγ3 : ∑ j ∈ Finset.range n, P[fun ω => |ξ j ω| ^ 3] ≤ ρ / σ :=
    calc ∑ j ∈ Finset.range n, P[fun ω => |ξ j ω| ^ 3]
        ≤ ∑ j ∈ Finset.range n, ρ / σ * P[fun ω => (ξ j ω) ^ 2] :=
          Finset.sum_le_sum fun j _ => hcube j
      _ = ρ / σ := by rw [← Finset.mul_sum, hvar, mul_one]
  have hBE := fun z => BerryEsseenWanted.berry_esseen_finsetSum_gaussian hξmeas hξindep hmem
    hmean hvar hγ hγ3 z
  -- the normalized sum
  set Z : (ℕ → ℝ) → ℝ := fun ω => ∑ j ∈ Finset.range n, ξ j ω with hZdef
  have hZmeas : Measurable Z := Finset.measurable_sum _ fun j _ => hξmeas j
  set μ₀ := p * ∑ i, x i with hμ₀
  have hZ : ∀ ω, Z ω = (∑ i : Fin n, oneInd (ω i) * x i - μ₀) / σ := by
    intro ω
    change ∑ j ∈ Finset.range n, ξ j ω = _
    rw [← Fin.sum_univ_eq_sum_range (fun j => ξ j ω)]
    simp only [ξ, hy, hμ₀, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set a := (c - r - μ₀) / σ with ha
  set b := (c + r - μ₀) / σ with hb
  set a' := a - r / σ with ha'
  have hsub : {ω : ℕ → ℝ | |∑ i : Fin n, oneInd (ω i) * x i - c| ≤ r} ⊆
      {ω | a ≤ Z ω ∧ Z ω ≤ b} := by
    intro ω hω
    have h := abs_le.mp (show |∑ i : Fin n, oneInd (ω i) * x i - c| ≤ r from hω)
    simp only [Set.mem_ofPred_eq, hZ, ha, hb]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith) hσ.le
    · exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hunion : P.real {ω | a ≤ Z ω ∧ Z ω ≤ b} + P.real {ω | Z ω ≤ a'} ≤
      P.real {ω | Z ω ≤ b} := by
    have ha'a : a' < a := by rw [ha']; linarith [div_pos hr hσ]
    rw [← measureReal_union]
    · refine measureReal_mono ?_
      rintro ω (⟨_, h⟩ | h)
      · exact h
      · change Z ω ≤ b
        have hab : a ≤ b := by
          rw [ha, hb]
          exact div_le_div_of_nonneg_right (by linarith) hσ.le
        linarith [show Z ω ≤ a' from h]
    · rw [Set.disjoint_left]
      rintro ω ⟨h1, _⟩ h2
      linarith [show Z ω ≤ a' from h2]
    · exact measurableSet_le hZmeas measurable_const
  have hb' := abs_le.mp (show |P.real {ω | Z ω ≤ b} - (gaussianReal 0 1).real (Set.Iic b)| ≤
    42 * (ρ / σ) from hBE b)
  have ha'' := abs_le.mp (show |P.real {ω | Z ω ≤ a'} - (gaussianReal 0 1).real (Set.Iic a')| ≤
    42 * (ρ / σ) from hBE a')
  have hlen : b - a' = 3 * r / σ := by
    rw [ha', ha, hb]
    field_simp
    ring
  have h3 : 0 < 3 * r / σ := by positivity
  have ha'b : a' ≤ b := by linarith
  have hG := gaussianReal_Iic_sub_le ha'b
  calc P.real {ω | |∑ i : Fin n, oneInd (ω i) * x i - c| ≤ r}
      ≤ P.real {ω | a ≤ Z ω ∧ Z ω ≤ b} := measureReal_mono hsub
    _ ≤ 3 * r / σ + 84 * (ρ / σ) := by linarith [hb'.2, ha''.1]

/-- Single-vector anticoncentration (inside the proof of Lemma 3.5 of the paper): a unit vector
has `levyConc p x r ≤ 1 - p + ε` for some `r > 0` depending only on `p` and `ε`. Large
`ℓ∞`-norm: condition on all but the largest coordinate. Small `ℓ∞`-norm: Berry–Esseen
(`berry_esseen_finsetSum_gaussian`). -/
theorem exists_levyConc_le_one_sub {p ε : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin n)), ‖x‖ = 1 →
      levyConc p (fun i => x i) r ≤ 1 - p + ε := by
  set σ := √(p * (1 - p)) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp₀ (by linarith))
  refine ⟨σ / 800, by positivity, fun n x hx => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right hε.le)
  have hsq : ∑ i, x i ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hx
    simpa [Real.norm_eq_abs, sq_abs] using hx
  by_cases hbig : ∃ k, σ / 200 ≤ |x k|
  · obtain ⟨k, hk⟩ := hbig
    exact levyConc_le_of_two_mul_lt_abs hp₀.le hp₁ _ k (by linarith)
  · push Not at hbig
    refine levyConc_le_of_forall fun c => ?_
    refine (smallBall_le_of_abs_le hp₀ hp₁ _ hsq (fun i => (hbig i).le) (by positivity) c).trans ?_
    rw [← hσdef]
    have h1 : 3 * (σ / 800) / σ = 3 / 800 := by field_simp
    have h2 : σ / 200 / σ = 1 / 200 := by field_simp
    rw [h1, h2]
    linarith

end MathlibExt.Probability.RandomBernoulliMatrices
