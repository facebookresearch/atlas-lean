/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LDScore
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.CovarianceLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional moments for a block of marginal association effects

For the block design `X`, block effects `β` and remainder `R = X₋ᵦ β₋ᵦ + ε`, the
phenotype is `X β + R`. Only the compression `Xᵀ C X` of the conditional residual covariance
`C` enters the score covariance. In particular, a sample-centered residual can have zero
variance in the all-ones direction without affecting these moments for centered columns.
No Gaussian approximation is asserted.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics.LDScore

namespace Domains.Biology.StatisticalGenetics.BlockConditionalLikelihood

variable {n p : ℕ}

/-- For a real block design `X` with `n` rows and phenotype vector `y`, the marginal
association scores are `Xᵀ y / n` (zero when `n = 0` by totalized division).

Sources: Hu et al., “Leveraging functional annotations in genetic risk prediction for human
complex diseases” (2017), Methods, “Calculation of posterior effect sizes”,
https://doi.org/10.1371/journal.pcbi.1005589. -/
noncomputable def blockScore (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  ((n : ℝ)⁻¹ • Xᵀ) *ᵥ y

private theorem score_split (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (r : Fin n → ℝ) :
    blockScore X (X *ᵥ β + r) = (ldCorr X : Matrix _ _ _) *ᵥ β + blockScore X r := by
  have h : ((n : ℝ)⁻¹ • Xᵀ) * X = ldCorr X := by
    ext i j
    simp [Matrix.mul_apply, ldCorr, div_eq_inv_mul, Finset.mul_sum, mul_assoc]
  rw [blockScore, Matrix.mulVec_add, Matrix.mulVec_mulVec, h, blockScore]

private theorem fiber_moments (X : Matrix (Fin n) (Fin p) ℝ) (H : ℝ)
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q]
    (hL : ∀ k, MemLp (fun r : Fin n → ℝ => r k) 2 Q)
    (h0 : ∀ k, (∫ r, r k ∂Q) = 0)
    (hC : Xᵀ * ((Matrix.of fun k l => cov[fun r => r k, fun r => r l; Q]) * X) =
      (1 - H) • (Xᵀ * X)) :
    (∀ i, (∫ r, blockScore X r i ∂Q) = 0) ∧
    ∀ i j, (∫ r, blockScore X r i * blockScore X r j ∂Q) = (1 - H) / n * ldCorr X i j := by
  let A : Matrix (Fin p) (Fin n) ℝ := (n : ℝ)⁻¹ • Xᵀ
  have hmean (i : Fin p) : (∫ r, blockScore X r i ∂Q) = 0 := by
    change (∫ r, ∑ k, A i k * r k ∂Q) = 0
    rw [integral_finsetSum _ (fun k _ => ((hL k).integrable (by norm_num)).const_mul _)]
    simp [integral_const_mul, h0]
  refine ⟨hmean, fun i j => ?_⟩
  have hc := EarthScience.covariance_linear_map (J := A) (X := id) hL i j
  change cov[fun r => blockScore X r i, fun r => blockScore X r j; Q] = _ at hc
  rw [covariance] at hc
  simp only [hmean, sub_zero] at hc
  let C := Matrix.of fun k l => cov[fun r : Fin n → ℝ => r k, fun r => r l; Q]
  calc
    _ = ∑ k, ∑ l, A i k * A j l * C k l := hc
    _ = (n : ℝ)⁻¹ ^ 2 * (Xᵀ * (C * X)) i j := by
      simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mul_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by
      change (n : ℝ)⁻¹ ^ 2 * (Xᵀ * (Matrix.of _ * X)) i j = _
      rw [hC]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
        ldCorr, div_eq_mul_inv]
      ring

private theorem descend {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω} {P : Measure[m₀] Ω}
    [IsProbabilityMeasure P] {f u : Ω → ℝ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (hu : StronglyMeasurable[m₁] u) (h : P[f | m₂] =ᵐ[P] u) : P[f | m₁] =ᵐ[P] u := by
  have hui : Integrable u P := integrable_condExp.congr h
  exact (condExp_condExp_of_le h₁ h₂).symm.trans ((condExp_congr_ae h).trans
    (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (h₁.trans h₂) hu hui)))

local notation "BlockData" n:max p:max => ((Fin n → Fin p → ℝ) × (Fin p → ℝ))

/-- Let `P` be a probability measure, `Z = (X, β)` a measurable random real `n × p` block
matrix and block-effect vector, and `R` the almost-everywhere measurable residual vector
(outside-block genetic signal plus environmental noise). Write `D = XᵀX/n`, `Y = Xβ + R`,
`S = XᵀY/n` and `u = Dβ`. Suppose that, almost surely, the conditional law of `R` given
`Z` has square-integrable coordinates, zero means and covariance matrix `C` satisfying
`Xᵀ C X = (1 − H) Xᵀ X`, where `H` is the block heritability parameter. No restriction is
placed on other directions. Assume each score and each product of residual scores `XᵀR/n` is
integrable under `P`. Then given **only `(D, β)`**, the conditional means
of `S` are `u` and the conditional centered cross moments are `(1 − H)D/n`, entry by entry
almost surely. No definiteness of `D` is needed; for `n = 0` the scores and `D` are zero.

Sources: Hu et al. (2017), Methods, “Calculation of posterior effect sizes”,
https://doi.org/10.1371/journal.pcbi.1005589. The sufficient conditional residual moment
hypotheses and the passage from the design to its Gram matrix are explicit in this derivation. -/
theorem block_conditional_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → (Fin n → Fin p → ℝ) × (Fin p → ℝ)) (hZ : Measurable Z)
    (R : Ω → Fin n → ℝ) (hR : AEMeasurable R P) (H : ℝ)
    (hQ : ∀ᵐ ω ∂P, let Q := condDistrib R Z P (Z ω)
      let X := Matrix.of (Z ω).1
      let C := Matrix.of fun k l => cov[fun r : Fin n → ℝ => r k, fun r => r l; Q]
      (∀ k, MemLp (fun r : Fin n → ℝ => r k) 2 Q) ∧ (∀ k, (∫ r, r k ∂Q) = 0) ∧
      Xᵀ * (C * X) = (1 - H) • (Xᵀ * X))
    (hS : ∀ i, Integrable (fun ω => blockScore (Matrix.of (Z ω).1)
      (Matrix.of (Z ω).1 *ᵥ (Z ω).2 + R ω) i) P)
    (hRR : ∀ i j, Integrable (fun ω => blockScore (Matrix.of (Z ω).1) (R ω) i *
      blockScore (Matrix.of (Z ω).1) (R ω) j) P) :
    let D := fun ω => ldCorr (Matrix.of (Z ω).1)
    let m := MeasurableSpace.comap (fun ω => (D ω, (Z ω).2)) inferInstance
    let S := fun ω => blockScore (Matrix.of (Z ω).1)
      (Matrix.of (Z ω).1 *ᵥ (Z ω).2 + R ω)
    let u := fun ω => (D ω : Matrix _ _ _) *ᵥ (Z ω).2
    (∀ i, P[fun ω => S ω i | m] =ᵐ[P] fun ω => u ω i) ∧
      ∀ i j, P[fun ω => (S ω i - u ω i) * (S ω j - u ω j) | m] =ᵐ[P]
        fun ω => (1 - H) / n * D ω i j := by
  classical
  let g : BlockData n p → BlockData p p := fun z => (ldCorr (Matrix.of z.1), z.2)
  let V := g ∘ Z
  let mZ := MeasurableSpace.comap Z inferInstance
  let m := MeasurableSpace.comap V inferInstance
  have hg : Measurable g := by
    change Measurable (fun z : BlockData n p =>
      ((fun i j => (∑ k, z.1 k i * z.1 k j) / (n : ℝ)), z.2))
    fun_prop
  have hm : m ≤ mZ := (hg.comp (Measurable.of_comap_le (le_refl mZ))).comap_le
  have hV : Measurable[m] V := Measurable.of_comap_le le_rfl
  let S : BlockData n p × (Fin n → ℝ) → Fin p → ℝ := fun w =>
    blockScore (Matrix.of w.1.1) (Matrix.of w.1.1 *ᵥ w.1.2 + w.2)
  let E : BlockData n p × (Fin n → ℝ) → Fin p → ℝ := fun w =>
    blockScore (Matrix.of w.1.1) w.2
  have hSm (i : Fin p) : Measurable (fun w => S w i) := by
    change Measurable (fun w : BlockData n p × (Fin n → ℝ) =>
      ∑ k, (n : ℝ)⁻¹ * w.1.1 k i * ((∑ j, w.1.1 k j * w.1.2 j) + w.2 k))
    fun_prop
  have hEm (i : Fin p) : Measurable (fun w => E w i) := by
    change Measurable (fun w : BlockData n p × (Fin n → ℝ) =>
      ∑ k, (n : ℝ)⁻¹ * w.1.1 k i * w.2 k)
    fun_prop
  have hf := hQ.mono fun ω h => fiber_moments (Matrix.of (Z ω).1) H _ h.1 h.2.1 h.2.2
  constructor
  · intro i
    have hu : Measurable (fun v : BlockData p p => ((v.1 : Matrix _ _ _) *ᵥ v.2) i) := by
      change Measurable (fun v : BlockData p p => ∑ j, v.1 i j * v.2 j)
      fun_prop
    apply descend hm hZ.comap_le (hu.comp hV).stronglyMeasurable
    apply (condExp_prod_ae_eq_integral_condDistrib hZ hR (hSm i).stronglyMeasurable (hS i)).trans
    filter_upwards [hf, hQ] with ω h q
    simp only [S, score_split, Pi.add_apply]
    have hi : Integrable (fun r => blockScore (Matrix.of (Z ω).1) r i)
        (condDistrib R Z P (Z ω)) :=
      integrable_finsetSum Finset.univ (f := fun k (r : Fin n → ℝ) =>
        (n : ℝ)⁻¹ * (Z ω).1 k i * r k) fun k _ => ((q.1 k).integrable (by norm_num)).const_mul _
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul, h.1,
      add_zero]
    rfl
  · intro i j
    have hv : Measurable (fun v : BlockData p p => (1 - H) / n * v.1 i j) := by fun_prop
    apply descend hm hZ.comap_le (hv.comp hV).stronglyMeasurable
    have hs := condExp_prod_ae_eq_integral_condDistrib hZ hR
      ((hEm i).mul (hEm j)).stronglyMeasurable (hRR i j)
    simp only [score_split, Pi.add_apply, add_sub_cancel_left]
    exact hs.trans (hf.mono fun ω h => h.2 i j)

namespace OrthogonalBlocks

local notation "sgn" => (fun b : Bool => cond b (1 : ℝ) (-1))

local notation "coin" => bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩)

/-- The law of four independent fair bits, the product of four equal-weight Bernoulli measures.

Sources: The finite counterexample to the block variance in Hu et al. (2017), Methods,
“Calculation of posterior effect sizes”, https://doi.org/10.1371/journal.pcbi.1005589,
is derived here. -/
noncomputable def law : Measure (Fin 4 → Bool) := Measure.pi fun _ => coin

/-- For four bits `w`, convert bits zero and one to signs `s,t` (true gives `+1`) and take
columns `s(1,1,−1,−1)` and `t(1,−1,1,−1)`. Each column forms its own one-marker block.

Sources: Counterexample derived here for Hu et al. (2017), Methods, “Calculation of posterior
effect sizes”, https://doi.org/10.1371/journal.pcbi.1005589. -/
def design (w : Fin 4 → Bool) : Matrix (Fin 4) (Fin 2) ℝ :=
  !![sgn (w 0), sgn (w 1); sgn (w 0), -sgn (w 1);
    -sgn (w 0), sgn (w 1); -sgn (w 0), -sgn (w 1)]

/-- For four bits `w`, the marker effects are `3u/5, 4v/5`, with signs `u,v` from bits two
and three respectively (true gives `+1`). Environmental noise is identically zero.

Sources: Counterexample derived here for Hu et al. (2017), Methods, “Calculation of posterior
effect sizes”, https://doi.org/10.1371/journal.pcbi.1005589. -/
noncomputable def effects (w : Fin 4 → Bool) : Fin 2 → ℝ :=
  ![3 / 5 * sgn (w 2), 4 / 5 * sgn (w 3)]

private theorem geometry (w : Fin 4 → Bool) :
    let X := design w
    let Y := X *ᵥ effects w
    IsStandardized X ∧ ldCorr X 0 1 = 0 ∧ (∑ k, Y k) = 0 ∧ (∑ k, Y k ^ 2) = 4 ∧
      blockScore X Y 0 = effects w 0 := by
  dsimp only
  have hX : IsStandardized (design w) := by
    intro j
    fin_cases j <;> simp [design, Fin.sum_univ_succ] <;> ring
  refine ⟨hX, ?_⟩
  cases a : w 0 <;> cases b : w 1 <;> cases c : w 2 <;> cases d : w 3 <;>
    norm_num [design, effects, blockScore, ldCorr, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, a, b, c, d]

/-- **Four individuals, two uncorrelated markers.** Under the product law of four fair bits, the
bits are jointly independent, the design is independent of the effect vector, and the two
effects are independent and centered. At every outcome, the design and the phenotype `Y = Xβ`
are standardized (zero sums and sums of squares four), the columns are orthogonal, and the
first marginal score equals the first effect. Its conditional variance given that effect and its
sample LD is identically zero. The first effect has variance `9/25`; at every outcome the
proposed `(1 − Var(β₁)) D₁₁ / 4` is instead `4/25`.

Sources: Hu et al. (2017), Methods, “Heritability partition” and “Calculation of posterior
effect sizes”, https://doi.org/10.1371/journal.pcbi.1005589, p. 9, block variance display.
The witness refutes the exact variance formula under the planned page’s independence and moment
assumptions. Its two-atom effects do not follow the paper’s Gaussian spike-and-slab priors; it
is not a counterexample under those priors. -/
theorem conditional_variance_counterexample :
    let β := fun w => effects w 0
    let D := fun w => ldCorr (design w) 0 0
    let Y := fun w => design w *ᵥ effects w
    let S := fun w => blockScore (design w) (Y w) 0
    let m := MeasurableSpace.comap (fun w => (β w, D w)) inferInstance
    iIndepFun (fun (i : Fin 4) (w : Fin 4 → Bool) => w i) law ∧
    IndepFun (fun w i j => design w i j) effects law ∧
    IndepFun (fun w => effects w 0) (fun w => effects w 1) law ∧
    (∀ k, (∫ w, effects w k ∂law) = 0) ∧
    (∀ w, IsStandardized (design w) ∧ ldCorr (design w) 0 1 = 0 ∧
      (∑ k, Y w k) = 0 ∧ (∑ k, Y w k ^ 2) = 4 ∧ S w = β w) ∧
    Var[S; law | m] = 0 ∧ Var[β; law] = 9 / 25 ∧
    ∀ w, (1 - Var[β; law]) / 4 * D w = 4 / 25 := by
  let : IsProbabilityMeasure law := by unfold law; infer_instance
  dsimp only
  have hmean (c : ℝ) (i : Fin 4) : (∫ w, c * sgn (w i) ∂law) = 0 := by
    unfold law
    rw [integral_comp_eval (X := fun _ : Fin 4 => Bool) (μ := fun _ => coin) (i := i)
      (f := fun b => c * sgn b)
      (measurable_of_finite _).aestronglyMeasurable]
    simp [integral_bernoulliMeasure, smul_eq_mul]
    ring
  have hm (j : Fin 2) : (∫ w, effects w j ∂law) = 0 := by
    fin_cases j
    · exact hmean _ 2
    · exact hmean _ 3
  have hv : Var[fun w => effects w 0; law] = 9 / 25 := by
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hm]
    have hsq (w : Fin 4 → Bool) : effects w 0 ^ 2 = 9 / 25 := by
      cases h : w 2 <;> norm_num [effects, h]
    simp [hsq]
  have ind : iIndepFun (fun (i : Fin 4) (w : Fin 4 → Bool) => w i) law :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  refine ⟨ind, ?_, ?_, hm, geometry, ?_, hv, fun w => ?_⟩
  · have pairs := ind.indepFun_prodMk_prodMk measurable_pi_apply 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
    exact pairs.comp
      (measurable_of_finite (fun z : Bool × Bool => fun i j =>
        design ![z.1, z.2, false, false] i j))
      (measurable_of_finite fun z : Bool × Bool => effects ![false, false, z.1, z.2])
  · exact (ind.indepFun (show (2 : Fin 4) ≠ 3 by decide)).comp
      (measurable_of_finite fun b => 3 / 5 * sgn b) (measurable_of_finite fun b => 4 / 5 * sgn b)
  · let B := fun w => (effects w 0, ldCorr (design w) 0 0)
    have hB : Measurable B := measurable_of_finite B
    have hi : Integrable (fun w => effects w 0) law := Integrable.of_finite
    let m := MeasurableSpace.comap B inferInstance
    have hb : Measurable[m] B := Measurable.of_comap_le le_rfl
    have hs : (fun w => blockScore (design w) (design w *ᵥ effects w) 0) = fun w => effects w 0 :=
      funext fun w => (geometry w).2.2.2.2
    have he : law[fun w => effects w 0 | m] = fun w => effects w 0 :=
      condExp_of_stronglyMeasurable hB.comap_le (measurable_fst.comp hb).stronglyMeasurable hi
    rw [hs]
    change Var[fun w => effects w 0; law | m] = 0
    simp [condVar, he]
  · rw [hv, (geometry w).1.ldCorr_self (by decide)]
    norm_num

end OrthogonalBlocks
end Domains.Biology.StatisticalGenetics.BlockConditionalLikelihood
