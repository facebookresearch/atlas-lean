/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LowRankMDPLowerBound
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Tests for low-rank Markov decision processes

* A low-rank decomposition with mixed features: the laws `3/5 δ_false + 2/5 δ_true` (after the
  action `true`) and `1/5 δ_false + 4/5 δ_true` (after `false`) on `Bool`, with the features
  `(3/5, 2/5)` and `(1/5, 4/5)` and the signed measures `δ_false` and `δ_true`, and the values of
  the factorization at `{false}` and `{true}`.
* Rotations: the quarter turn `(a, b) ↦ (-b, a)` turns the feature `(3/5, 2/5)` into `(-2/5, 3/5)`
  and the signed measures into `-δ_true` and `δ_false`; the orthogonal map `-1` gives a second
  decomposition, which differs in both embeddings.
* The dimension: a decomposition of dimension `2` gives one of dimension `5`; padding appends a zero
  coordinate to the features; the uniform law from every pair has a decomposition of dimension `1`,
  so its transition laws span a space of dimension at most `1`, and a decomposition of dimension
  `2`.
* The normalizations: the features `(2, 0)` with `(δ_false / 2, 0)` factor `δ_false` but have norm
  `2`; the features `(3/5, 2/5)` and `(2/5, 3/5)` with `3 δ_false - 2 δ_true` and
  `3 δ_true - 2 δ_false` factor the laws `δ_x` but fail the integrated normalization.
* The bound of Lemma 1 is attained: the model transition `(δ_false + δ_true) / 2` against
  `δ_false`, for the indicator of `{false}`, has backup error `1/2` and total variation distance
  `1/2`, while Mathlib's `etvDist` between them is `1`.
* The state-action distributions of a deterministic process and policy; the exact model is
  uniformly `0`-accurate, and the model with its two signed measures swapped is not uniformly
  `1/10`-accurate; Lemma 1 for the exact model and the indicator of `{false}`, with `θ = (1, 0)`.
* Realizability by singleton classes, and its failure with an empty class.
* A tabular process on two states and two actions is a low-rank MDP of dimension `4`.
* The states of the lower bound: the bijection `equivSum` on `State 2`, its five elements, and the
  reward.
* The two-stage protocol of the lower bound: an observation of probability `1/2`, and a policy of
  value `1/2`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.LowRankMDPTests

/-! ### A decomposition with mixed features -/

-- The laws `3/5 δ_false + 2/5 δ_true` (after the action `true`) and `1/5 δ_false + 4/5 δ_true`
-- (after `false`), from every state.
noncomputable def T₀ : Bool × Bool → Measure Bool := fun xa =>
  if xa.2 then
    ENNReal.ofReal (3 / 5) • Measure.dirac false + ENNReal.ofReal (2 / 5) • Measure.dirac true
  else ENNReal.ofReal (1 / 5) • Measure.dirac false + ENNReal.ofReal (4 / 5) • Measure.dirac true

-- The features `(3/5, 2/5)` and `(1/5, 4/5)`.
noncomputable def φ₀ : Bool × Bool → EuclideanSpace ℝ (Fin 2) := fun xa =>
  if xa.2 then WithLp.toLp 2 ![3 / 5, 2 / 5] else WithLp.toLp 2 ![1 / 5, 4 / 5]

-- The signed measures `δ_false` and `δ_true`.
noncomputable def μ₀ : Fin 2 → SignedMeasure Bool := fun i =>
  (Measure.dirac (decide (i = 1))).toSignedMeasure

theorem T₀_real_apply (xa : Bool × Bool) (B : Set Bool) :
    (T₀ xa).real B = φ₀ xa 0 * B.indicator 1 false + φ₀ xa 1 * B.indicator 1 true := by
  rcases xa with ⟨x, _ | _⟩ <;> by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;>
    simp [T₀, φ₀, measureReal_def, Measure.dirac_apply', hf, ht, ENNReal.toReal_add] <;> norm_num

instance (xa : Bool × Bool) : IsProbabilityMeasure (T₀ xa) := by
  constructor
  have hfin : T₀ xa univ ≠ ⊤ := by rcases xa with ⟨x, _ | _⟩ <;> simp [T₀]
  rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, T₀_real_apply]
  rcases xa with ⟨x, _ | _⟩ <;> simp [φ₀] <;> norm_num

-- `(φ₀, μ₀)` is a low-rank decomposition of `T₀`.
theorem isLowRankDecomposition₀ : IsLowRankDecomposition T₀ φ₀ μ₀ where
  transition_eq xa B hB := by
    rw [T₀_real_apply, Fin.sum_univ_two]
    simp [μ₀, Measure.toSignedMeasure_apply_measurable hB]
  norm_le_one xa := by
    rcases xa with ⟨x, _ | _⟩ <;>
      simp [φ₀, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_one] <;> norm_num
  integratedNormalization :=
    integratedNormalization_of_isProbabilityMeasure fun i : Fin 2 => Measure.dirac (decide (i = 1))

-- After the action `true` the law gives `{false}` the mass `3/5`, and so does the factorization.
example : (T₀ (false, true)).real {false} = 3 / 5 := by
  simp [T₀_real_apply, φ₀]

example : ∑ i, φ₀ (false, true) i * μ₀ i {false} = 3 / 5 := by
  simp [Fin.sum_univ_two, φ₀, μ₀]

-- After `false` it gives `{true}` the mass `4/5`.
example : ∑ i, φ₀ (true, false) i * μ₀ i {true} = 4 / 5 := by
  simp [Fin.sum_univ_two, φ₀, μ₀]

/-! ### Rotations -/

-- The rotation by a quarter turn, `(a, b) ↦ (-b, a)`: swap the coordinates, then negate the first.
noncomputable def rot : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem rot_apply (v : EuclideanSpace ℝ (Fin 2)) : rot v = WithLp.toLp 2 ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [rot, Equiv.piCongrLeft'_apply]

-- The rotated pair is a low-rank decomposition of `T₀` with a negative coordinate: the feature
-- `(3/5, 2/5)` becomes `(-2/5, 3/5)`.
example : IsLowRankDecomposition T₀ (fun xa => rot (φ₀ xa))
    (SignedMeasure.mapVector (rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) μ₀) :=
  isLowRankDecomposition₀.rotate rot

example : rot (φ₀ (false, true)) = WithLp.toLp 2 ![-2 / 5, 3 / 5] := by
  simp [rot_apply, φ₀, neg_div]

-- The rotated measures are `-δ_true` and `δ_false`.
example (B : Set Bool) (hB : MeasurableSet B) :
    SignedMeasure.mapVector (rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        μ₀ 0 B = -(Measure.dirac true).real B ∧
      SignedMeasure.mapVector (rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        μ₀ 1 B = (Measure.dirac false).real B := by
  simp only [SignedMeasure.mapVector_apply]
  change rot _ 0 = _ ∧ rot _ 1 = _
  simp [rot_apply, μ₀, Measure.toSignedMeasure_apply_measurable hB]

-- The pair `(-φ₀, -μ₀)`, from the orthogonal map `-1`, is a second decomposition, and it differs
-- from `(φ₀, μ₀)` in both embeddings.
example : IsLowRankDecomposition T₀ (-φ₀) (-μ₀) ∧ -φ₀ ≠ φ₀ ∧ -μ₀ ≠ μ₀ :=
  ⟨isLowRankDecomposition₀.not_unique.2.1,
    isLowRankDecomposition₀.not_unique.2.2 (false, false) inferInstance⟩

example : SignedMeasure.mapVector (-LinearMap.id) μ₀ = -μ₀ := SignedMeasure.mapVector_neg_id μ₀

/-! ### The dimension -/

-- `T₀` admits decompositions of dimension `2`, and so of every dimension `d ≥ 2`, such as `5`.
theorem admits₀ : AdmitsLowRankDecomposition T₀ 2 :=
  ⟨inferInstance, φ₀, μ₀, isLowRankDecomposition₀⟩

example : AdmitsLowRankDecomposition T₀ 5 :=
  admits₀.finrank_span_le_and_mono.2 5 (by norm_num)

-- Padding appends a zero coordinate to the features: `(3/5, 2/5)` becomes `(3/5, 2/5, 0)`.
example : (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (φ₀ (true, true)).ofLp 0) :
      EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![3 / 5, 2 / 5, 0] := by
  ext i
  fin_cases i <;> simp [φ₀, Fin.snoc]

-- The uniform law on `Bool` from every pair.
noncomputable def Tc : Bool × Bool → Measure Bool := fun _ =>
  ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true

instance (xa : Bool × Bool) : IsProbabilityMeasure (Tc xa) := by
  constructor
  simp only [Tc, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- `Tc` has a decomposition of dimension `1`, so its transition laws span a space of dimension at
-- most `1`, and it also admits one of dimension `2`, which exceeds that dimension.
example : Module.finrank ℝ (Submodule.span ℝ
      {σ : SignedMeasure Bool | ∃ xa, ∀ B, MeasurableSet B → σ B = (Tc xa).real B}) < 2 ∧
    AdmitsLowRankDecomposition Tc 2 := by
  have h1 : AdmitsLowRankDecomposition Tc 1 :=
    ⟨inferInstance, fun _ => EuclideanSpace.single 0 1,
      fun _ => (Tc (false, false)).toSignedMeasure,
      fun xa B hB => by simp [Tc, Measure.toSignedMeasure_apply_measurable hB], fun _ => by simp,
      integratedNormalization_of_isProbabilityMeasure fun _ => Tc (false, false)⟩
  obtain ⟨⟨-, hle⟩, hmono⟩ := h1.finrank_span_le_and_mono
  exact ⟨by omega, hmono 2 (by norm_num)⟩

/-! ### The normalizations -/

-- The deterministic law `δ_false`.
noncomputable def Tf : Bool × Unit → Measure Bool := fun _ => Measure.dirac false

-- `φ = (2, 0)` and `μ = (δ_false / 2, 0)` factor `Tf`, but `‖φ‖ = 2 > 1`, so they are no low-rank
-- decomposition; `φ = (1, 0)` and `μ = (δ_false, 0)` are one.
example : (∀ xa B, MeasurableSet B → (Tf xa).real B =
      ∑ i, (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) i *
        ![(1 / 2 : ℝ) • (Measure.dirac false).toSignedMeasure, 0] i B) ∧
    ¬ IsLowRankDecomposition Tf (fun _ => WithLp.toLp 2 ![2, 0])
      ![(1 / 2 : ℝ) • (Measure.dirac false).toSignedMeasure, 0] ∧
    IsLowRankDecomposition Tf (fun _ => WithLp.toLp 2 ![1, 0])
      ![(Measure.dirac false).toSignedMeasure, 0] := by
  refine ⟨fun xa B hB => ?_, fun h => ?_, ⟨fun xa B hB => ?_, fun xa => ?_, ?_⟩⟩
  · simp [Tf, Fin.sum_univ_two, Measure.toSignedMeasure_apply_measurable hB]
  · have := h.norm_le_one (false, ())
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two] at this
  · simp [Tf, Fin.sum_univ_two, Measure.toSignedMeasure_apply_measurable hB]
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · intro g hg hg01
    have hv : (WithLp.toLp 2 fun i => ∫ᵛ x, g x ∂<•(![(Measure.dirac false).toSignedMeasure, 0] :
        Fin 2 → SignedMeasure Bool) i : EuclideanSpace ℝ (Fin 2)) =
          WithLp.toLp 2 ![g false, 0] := by
      ext i
      fin_cases i <;> simp
    rw [hv, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have := hg01 false
    simp only [Fin.sum_univ_two, Fintype.card_fin]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, norm_zero]
    norm_num
    nlinarith [this.1, this.2]

-- The law `δ_x` from the state `x`, with the features `(3/5, 2/5)` at `false` and `(2/5, 3/5)` at
-- `true`, of norm at most one.
noncomputable def Tx : Bool × Unit → Measure Bool := fun xa => Measure.dirac xa.1

noncomputable def φx : Bool × Unit → EuclideanSpace ℝ (Fin 2) := fun xa =>
  if xa.1 then WithLp.toLp 2 ![2 / 5, 3 / 5] else WithLp.toLp 2 ![3 / 5, 2 / 5]

-- The signed measures `3 δ_false - 2 δ_true` and `3 δ_true - 2 δ_false`.
noncomputable def μbad : Fin 2 → SignedMeasure Bool :=
  ![(3 : ℝ) • (Measure.dirac false).toSignedMeasure -
      (2 : ℝ) • (Measure.dirac true).toSignedMeasure,
    (3 : ℝ) • (Measure.dirac true).toSignedMeasure -
      (2 : ℝ) • (Measure.dirac false).toSignedMeasure]

-- `(φx, μbad)` factors `Tx` with features of norm at most one, but the indicator of `{false}` has
-- integrals `(3, -2)`, of norm `√13 > √2`: the integrated normalization fails, so the pair is no
-- low-rank decomposition. The features `e_x` with `(δ_false, δ_true)` are one.
example : (∀ xa B, MeasurableSet B → (Tx xa).real B = ∑ i, φx xa i * μbad i B) ∧
    (∀ xa, ‖φx xa‖ ≤ 1) ∧ ¬ IsLowRankDecomposition Tx φx μbad ∧
    IsLowRankDecomposition Tx (fun xa => EuclideanSpace.single (if xa.1 then 1 else 0) 1)
      (fun i : Fin 2 => (Measure.dirac (decide (i = 1))).toSignedMeasure) := by
  have htr : ∀ xa B, MeasurableSet B → (Tx xa).real B = ∑ i, φx xa i * μbad i B :=
      fun xa B hB => by
    rcases xa with ⟨_ | _, _⟩ <;>
      simp [Tx, φx, μbad, Fin.sum_univ_two, Measure.toSignedMeasure_apply_measurable hB] <;> ring
  refine ⟨htr, fun xa => ?_, fun h => ?_, ⟨fun xa B hB => ?_, fun xa => by simp,
    integratedNormalization_of_isProbabilityMeasure fun i : Fin 2 =>
      Measure.dirac (decide (i = 1))⟩⟩
  · rcases xa with ⟨_ | _, _⟩ <;>
      simp [φx, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_one] <;> norm_num
  · have hg := h.integratedNormalization (({false} : Set Bool).indicator fun _ => 1)
      (measurable_const.indicator (measurableSet_singleton false)) fun x => by
        by_cases hx : x ∈ ({false} : Set Bool) <;> simp [hx]
    have hint : ∀ i, ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂<•μbad i =
        μbad i {false} := fun i => by
      rw [VectorMeasure.integral_indicator (measurableSet_singleton false),
        VectorMeasure.setIntegral_const]
      simp
    simp only [hint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fintype.card_fin] at hg
    rw [Real.sqrt_le_sqrt_iff (by norm_num)] at hg
    simp [μbad, Measure.toSignedMeasure_apply_measurable (measurableSet_singleton false)] at hg
    norm_num at hg
  · rcases xa with ⟨_ | _, _⟩ <;>
      simp [Tx, Measure.toSignedMeasure_apply_measurable hB]

/-! ### The backup bound of Lemma 1 -/

-- The model transition `(δ_false + δ_true) / 2`, with `c = (1/2, 1/2)` and `μ = (δ_false, δ_true)`,
-- against the law `δ_false`, for `V` the indicator of `{false}`: `θ = (1, 0)`, the model's backup
-- `⟪θ, c⟫ = 1/2` is `1/2` away from the backup `1` under `δ_false`, and the total variation
-- distance is `1/2` too, so the bound of `SignedMeasure.eNorm_inner_sub_integral_le` is attained.
theorem backup_tight :
    ‖⟪(WithLp.toLp 2 fun i => ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂<•μ₀ i :
        EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![1 / 2, 1 / 2]⟫_ℝ -
      ∫ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂(Measure.dirac false)‖ₑ =
        ENNReal.ofReal (1 / 2) ∧
    (⨆ (B : Set Bool) (_ : MeasurableSet B),
      ‖∑ i, (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) i * μ₀ i B -
        (Measure.dirac false).real B‖ₑ) = ENNReal.ofReal (1 / 2) := by
  constructor
  · have hθ : (WithLp.toLp 2 fun i => ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x
        ∂<•μ₀ i : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 0] := by
      ext i
      fin_cases i <;> simp [μ₀]
    rw [hθ, Real.eNorm_eq_ofReal_abs]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [ENNReal.ofReal_div_of_pos two_pos]
  · refine le_antisymm (iSup₂_le fun B hB => ?_) (le_iSup₂_of_le {false}
      (measurableSet_singleton false) ?_)
    · rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;>
        simp [μ₀, Fin.sum_univ_two, Measure.toSignedMeasure_apply_measurable hB, hf, ht] <;>
        norm_num
    · rw [Real.eNorm_eq_ofReal_abs]
      simp [μ₀, Fin.sum_univ_two,
        Measure.toSignedMeasure_apply_measurable (measurableSet_singleton false)]
      norm_num [ENNReal.ofReal_div_of_pos two_pos]

-- Mathlib's total variation distance between the same two laws is `1`, twice `1/2`.
example : VectorMeasure.etvDist
    (∑ i, (WithLp.toLp 2 ![1 / 2, 1 / 2] : EuclideanSpace ℝ (Fin 2)) i • μ₀ i)
      (Measure.dirac false).toSignedMeasure = 1 := by
  rw [← (SignedMeasure.iSup_eNorm_sum_sub_le_etvDist (Measure.dirac false) _ μ₀).2 inferInstance
    (by simp [μ₀, Fin.sum_univ_two]; norm_num), backup_tight.2]
  norm_num [ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-! ### State-action distributions and accurate models -/

-- The kernel of `T₀`, the same at both stages.
noncomputable def K₀ : Fin 2 → Kernel (Bool × Bool) Bool := fun _ => Kernel.ofFunOfCountable T₀

instance (h : Fin 2) : IsMarkovKernel (K₀ h) :=
  ⟨fun xa => inferInstanceAs (IsProbabilityMeasure (T₀ xa))⟩

-- The policy that always plays `true`.
noncomputable def πtrue : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)

instance : IsMarkovKernel πtrue := by
  unfold πtrue
  infer_instance

-- The kernel that moves to the state chosen by the action.
noncomputable def Kmove : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.snd measurable_snd

theorem dirac_compProd_πtrue (a : Bool) : Measure.dirac a ⊗ₘ πtrue = Measure.dirac (a, true) := by
  ext s hs
  rw [Measure.dirac_compProd_apply hs, πtrue, Kernel.const_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hs), Measure.dirac_apply' _ hs]
  rfl

-- With `Kmove` at both stages and the policy `πtrue` from the start `false` with the action
-- `false`, the state-action pairs are `(false, false)`, then `(false, true)` and `(true, true)`;
-- after the stage `2` the distribution is `0`.
example :
    stateActionLaw (fun _ : Fin 2 => Kmove) false false πtrue 1 = Measure.dirac (false, true) ∧
    stateActionLaw (fun _ : Fin 2 => Kmove) false false πtrue 2 = Measure.dirac (true, true) ∧
    stateActionLaw (fun _ : Fin 2 => Kmove) false false πtrue 3 = 0 := by
  have h1 : stateActionLaw (fun _ : Fin 2 => Kmove) false false πtrue 1 =
      Measure.dirac (false, true) := by
    rw [stateActionLaw_succ _ _ _ _ (by norm_num), stateActionLaw_zero,
      Measure.dirac_bind Kmove.measurable, Kmove, Kernel.deterministic_apply, dirac_compProd_πtrue]
  refine ⟨h1, ?_, stateActionLaw_eq_zero _ _ _ _ (by norm_num)⟩
  rw [stateActionLaw_succ _ _ _ _ (by norm_num), h1, Measure.dirac_bind Kmove.measurable, Kmove,
    Kernel.deterministic_apply, dirac_compProd_πtrue]

-- The exact model `(φ₀, μ₀)` of `K₀` is uniformly `0`-accurate.
theorem accurate₀ : IsUniformlyAccurateModel K₀ false false (fun _ => φ₀) (fun _ => μ₀) 0 := by
  intro π _ h
  have h0 : ∀ xa, (⨆ (B : Set Bool) (_ : MeasurableSet B),
      ‖∑ i, φ₀ xa i * μ₀ i B - (K₀ h xa).real B‖ₑ) = 0 := fun xa =>
    le_antisymm (iSup₂_le fun B hB => by
      rw [show (K₀ h xa).real B = (T₀ xa).real B from rfl,
        isLowRankDecomposition₀.transition_eq xa B hB]
      simp) bot_le
  dsimp only
  rw [lintegral_congr h0, lintegral_zero]
  exact bot_le

-- The model with the two signed measures swapped, `(δ_true, δ_false)`, is not uniformly
-- `1/10`-accurate: from the start `(false, false)` its transition gives `{false}` the mass `4/5`,
-- and `T₀` gives it `1/5`.
example : ¬ IsUniformlyAccurateModel K₀ false false (fun _ => φ₀)
    (fun _ i => μ₀ (Equiv.swap 0 1 i)) (1 / 10) := by
  intro hM
  have h := hM πtrue inferInstance 0
  rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, stateActionLaw_zero, lintegral_dirac] at h
  dsimp only at h
  have hval : ‖∑ i, φ₀ (false, false) i * μ₀ (Equiv.swap 0 1 i) {false} -
      (K₀ 0 (false, false)).real {false}‖ₑ = ENNReal.ofReal (3 / 5) := by
    rw [show (K₀ 0 (false, false)).real {false} = (T₀ (false, false)).real {false} from rfl,
      T₀_real_apply, Real.eNorm_eq_ofReal_abs]
    congr 1
    simp [φ₀, μ₀, Fin.sum_univ_two,
      Measure.toSignedMeasure_apply_measurable (measurableSet_singleton false)]
    norm_num
  have := (le_iSup₂_of_le (f := fun (B : Set Bool) (_ : MeasurableSet B) =>
    ‖∑ i, φ₀ (false, false) i * μ₀ (Equiv.swap 0 1 i) B - (K₀ 0 (false, false)).real B‖ₑ)
    {false} (measurableSet_singleton false) hval.symm.le).trans h
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

-- Lemma 1 for the exact model and the indicator `V` of `{false}`, with `θ = (1, 0)`: the backups
-- under the model and under `K₀` agree, for every policy and stage, up to `0`.
example (π : Kernel Bool Bool) [IsMarkovKernel π] (h : Fin 2) :
    ∫⁻ xa, ‖⟪(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)), φ₀ xa⟫_ℝ -
      ∫ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x ∂(K₀ h xa)‖ₑ
        ∂(stateActionLaw K₀ false false π h) ≤ ENNReal.ofReal 0 := by
  have hθ : (WithLp.toLp 2 fun i => ∫ᵛ x, ({false} : Set Bool).indicator (fun _ => (1 : ℝ)) x
      ∂<•μ₀ i : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![1, 0] := by
    ext i
    fin_cases i <;> simp [μ₀]
  have := accurate₀.lintegral_backup_error_le h (V := ({false} : Set Bool).indicator fun _ => 1)
    (measurable_const.indicator (measurableSet_singleton false)) (fun x => by
      by_cases hx : x ∈ ({false} : Set Bool) <;> simp [hx]) π inferInstance
  rwa [hθ] at this

/-! ### Realizability -/

-- The classes `{φ₀}` and `{μ₀}` realize the process with `T₀` at both stages, which is so a
-- low-rank MDP of dimension `2`; without a second embedding, the empty class does not.
theorem realizable₀ : IsLowRankRealizable K₀ {φ₀} {μ₀} :=
  ⟨fun _ xa => inferInstanceAs (IsProbabilityMeasure (T₀ xa)), finite_singleton _,
    finite_singleton _, fun _ => ⟨φ₀, rfl, μ₀, rfl, isLowRankDecomposition₀⟩⟩

example : IsLowRankMDP K₀ 2 := realizable₀.isLowRankMDP

example : ¬ IsLowRankRealizable K₀ {φ₀} (∅ : Set (Fin 2 → SignedMeasure Bool)) := fun h => by
  obtain ⟨_, _, μ, hμ, _⟩ := h.2.2.2 0
  exact hμ

/-! ### Linear MDPs -/

-- A tabular process on two states and two actions, a linear MDP with the standard basis vectors
-- as features and its Markov kernels as signed measures, which satisfy the integrated
-- normalization, is a low-rank MDP of dimension `4`.
example (P : Fin 3 → Kernel (Bool × Bool) Bool) [∀ h, IsMarkovKernel (P h)]
    (r : Fin 3 → Bool × Bool → ℝ) (hrm : ∀ h, Measurable (r h))
    (hr : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1) : IsLowRankMDP P 4 := by
  obtain ⟨-, hL, hst⟩ := isLinearMDP_tabular P r hrm hr
  exact (hL.isLowRankMDP fun h => ⟨_, _, hst h,
    integratedNormalization_of_isProbabilityMeasure fun xa => P h xa⟩).1

/-! ### The states of the lower bound -/

-- `State 2` has the five states `start`, `mid 0`, `mid 1`, `good` and `bad`, which `equivSum` sends
-- to `inr 0`, `inl 0`, `inl 1`, `inr 1` and `inr 2`; the reward is `1` at `good` and `0` at `bad`,
-- at `start` and at the states `mid j`.
example : LowRankLowerBound.State.equivSum (.start : LowRankLowerBound.State 2) = .inr 0 ∧
    LowRankLowerBound.State.equivSum (.mid 0 : LowRankLowerBound.State 2) = .inl 0 ∧
    LowRankLowerBound.State.equivSum (.mid 1 : LowRankLowerBound.State 2) = .inl 1 ∧
    LowRankLowerBound.State.equivSum (.good : LowRankLowerBound.State 2) = .inr 1 ∧
    LowRankLowerBound.State.equivSum (.bad : LowRankLowerBound.State 2) = .inr 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : Fintype.card (LowRankLowerBound.State 2) = 5 := by
  rw [Fintype.card_congr LowRankLowerBound.State.equivSum]
  simp

example : LowRankLowerBound.reward 2 .good = 1 ∧ LowRankLowerBound.reward 2 .bad = 0 ∧
    LowRankLowerBound.reward 2 .start = 0 ∧ LowRankLowerBound.reward 2 (.mid 1) = 0 := by
  simp [LowRankLowerBound.reward]

/-! ### The two-stage protocol of the lower bound -/

-- One episode with the state `x₁` uniform on `Bool`, the transition to `x₂ = x₁ && a₁` and the
-- algorithm that plays `a₁ = x₁`: the observation `(true, true, true)` has probability `1/2`.
example : twoStageHistoryLaw (PMF.uniformFintype Bool) (fun x a => PMF.pure (x && a))
    (fun _ _ x => PMF.pure x) 1 (fun _ => (true, true, true)) = 1 / 2 := by
  have hs : ∀ e : Bool × Bool × Bool,
      (Fin.snoc (α := fun _ => Bool × Bool × Bool) Fin.elim0 e : Fin 1 → Bool × Bool × Bool) =
        fun _ => e := fun e => funext fun i => by fin_cases i; rfl
  simp only [twoStageHistoryLaw, PMF.pure_bind, PMF.bind_apply, PMF.map_apply, PMF.pure_apply,
    tsum_bool, PMF.uniformFintype_apply, Fintype.card_bool, hs, funext_iff, forall_const]
  simp

-- The policy that always plays `true` has value `1/2` for the reward `1` at `true`.
example : twoStageValue (PMF.uniformFintype Bool) (fun x a => PMF.pure (x && a))
    (fun x => if x then 1 else 0) (fun _ => PMF.pure true) = 1 / 2 := by
  rw [twoStageValue, PMF.expect_eq_sum]
  simp [PMF.uniformFintype_apply]

end Cslib.Algorithms.Lean.MarkovDecision.LowRankMDPTests
