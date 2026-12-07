/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# A complete countably dimensional space without the invariant subspace property

Copied from a prior formalization of Stanislav Shkarin's paper
*A complete locally convex space of countable dimension admitting an operator with no
invariant subspaces* (arXiv:1009.2644v1, Theorem 1.3),
`FormalizedPapers/FunctionalAnalysis/Shkarin2010/InvariantSubspaces/Existence.lean`.
The original Lean proof producer is unverified.

The construction equips finitely supported complex sequences with harmonic-weight
seminorms and uses the sum of the forward and backward shifts as the operator.
-/

open Filter Set Topology
open scoped NNReal ENNReal

namespace LocallyConvexSpace

noncomputable section

namespace CountableDimNoInvariantSubspace

private def harmonic (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def Small (A : Set ℕ) : Prop := Summable (A.indicator harmonic)

private lemma harmonic_pos (n : ℕ) : 0 < harmonic n := by
  unfold harmonic
  positivity

private lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := (harmonic_pos n).le

private lemma harmonic_succ_le (n : ℕ) : harmonic (n + 1) ≤ harmonic n := by
  unfold harmonic
  apply one_div_le_one_div_of_le
  · positivity
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith

private lemma harmonic_le_two_succ (n : ℕ) : harmonic n ≤ 2 * harmonic (n + 1) := by
  unfold harmonic
  simp only [Nat.cast_add, Nat.cast_one]
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
  rw [show 2 * (1 / ((n : ℝ) + 1 + 1)) = 2 / ((n : ℝ) + 1 + 1) by ring]
  apply (div_le_div_iff₀ h h').2
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma harmonic_pred_le (n : ℕ) : harmonic (n - 1) ≤ 2 * harmonic n := by
  cases n with
  | zero => simp [harmonic]
  | succ n => simpa using harmonic_le_two_succ n

private lemma small_empty : Small ∅ := by simp [Small]

private lemma small_finite {A : Set ℕ} (hA : A.Finite) : Small A := by
  classical
  apply summable_of_ne_finset_zero (s := hA.toFinset)
  intro n hn
  exact indicator_of_notMem (by simpa using hn) _

private lemma Small.union {A B : Set ℕ} (hA : Small A) (hB : Small B) : Small (A ∪ B) := by
  apply Summable.of_nonneg_of_le (fun n => indicator_nonneg (fun _ _ => harmonic_nonneg _) _) _
    (hA.add hB)
  intro n
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;>
    simp [ha, hb, harmonic_nonneg]

private lemma not_small_univ : ¬ Small univ := by
  intro h
  have h₀ : Summable harmonic := by simpa only [Small, indicator_univ] using h
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) at h₀
  have h' : Summable (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h₀
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h')

private lemma Small.exists_ge_notMem {A : Set ℕ} (hA : Small A) (N : ℕ) :
    ∃ n, N ≤ n ∧ n ∉ A := by
  classical
  by_contra h
  push Not at h
  have heq : A ∪ (Finset.range N : Set ℕ) = univ := by
    apply eq_univ_of_forall
    intro n
    by_cases hn : N ≤ n
    · exact Or.inl (h n hn)
    · exact Or.inr (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
  exact not_small_univ (heq ▸ hA.union (small_finite (Finset.finite_toSet _)))

private lemma Small.preimage_succ {A : Set ℕ} (hA : Small A) :
    Small ((fun n : ℕ => n + 1) ⁻¹' A) := by
  have h : Summable (fun n => A.indicator harmonic (n + 1)) := (summable_nat_add_iff 1).2 hA
  apply Summable.of_nonneg_of_le (fun n => indicator_nonneg (fun _ _ => harmonic_nonneg _) _) _
    (h.mul_left 2)
  intro n
  by_cases hn : n + 1 ∈ A
  · simpa [hn] using harmonic_le_two_succ n
  · simp [hn]

private lemma Small.preimage_pred {A : Set ℕ} (hA : Small A) :
    Small ((fun n : ℕ => n - 1) ⁻¹' A) := by
  apply (summable_nat_add_iff 1).1
  apply Summable.of_nonneg_of_le (fun n => indicator_nonneg (fun _ _ => harmonic_nonneg _) _) _ hA
  intro n
  by_cases hn : n ∈ A
  · simpa [hn] using harmonic_succ_le n
  · simp [hn]

private lemma infinite_small_subset {A : Set ℕ} (hA : A.Infinite) :
    ∃ B : Set ℕ, B ⊆ A ∧ B.Infinite ∧ Small B := by
  classical
  let : Infinite A := hA.to_subtype
  let e := Nat.orderEmbeddingOfSet A
  let b : ℕ → ℕ := fun n => e (2 ^ n)
  have hp : StrictMono (fun n : ℕ => 2 ^ n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ]
    have := Nat.pow_pos (n := n) (by norm_num : 0 < (2 : ℕ))
    omega
  have hb : StrictMono b := e.strictMono.comp hp
  have hbA (n : ℕ) : b n ∈ A := (Nat.Subtype.ofNat A (2 ^ n)).property
  have hge (n : ℕ) : 2 ^ n ≤ b n := e.strictMono.id_le _
  refine ⟨range b, range_subset_iff.2 hbA, infinite_range_of_injective hb.injective, ?_⟩
  apply summable_subtype_iff_indicator.1
  apply (Equiv.ofInjective b hb.injective).summable_iff.1
  apply Summable.of_nonneg_of_le (fun n => harmonic_nonneg _) _ summable_geometric_two
  intro n
  change harmonic (b n) ≤ (1 / 2 : ℝ) ^ n
  rw [harmonic, div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact (by exact_mod_cast hge n : (2 : ℝ) ^ n ≤ (b n : ℝ)).trans (by linarith)

private structure Weight where
  val : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ val n
  control : ∃ A : Set ℕ, Small A ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n ∉ A, val n ≤ C * harmonic n

local instance : CoeFun Weight (fun _ => ℕ → ℝ) := ⟨Weight.val⟩

private def baseWeight : Weight where
  val := harmonic
  nonneg := harmonic_nonneg
  control := ⟨∅, small_empty, 1, zero_le_one, fun n _ => by simp⟩

private def sparseWeight (A : Set ℕ) (hA : Small A) (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n) : Weight where
  val := A.indicator v
  nonneg := fun n => indicator_nonneg (fun n _ => hv n) n
  control := ⟨A, hA, 0, le_rfl, fun n hn => by simp [hn]⟩

private def Weight.succ (w : Weight) : Weight where
  val := fun n => w (n + 1)
  nonneg := fun n => w.nonneg (n + 1)
  control := by
    obtain ⟨A, hA, C, hC, hw⟩ := w.control
    exact ⟨(fun n : ℕ => n + 1) ⁻¹' A, hA.preimage_succ, C, hC,
      fun n hn => (hw (n + 1) hn).trans (mul_le_mul_of_nonneg_left (harmonic_succ_le n) hC)⟩

private def Weight.pred (w : Weight) : Weight where
  val := fun n => w (n - 1)
  nonneg := fun n => w.nonneg (n - 1)
  control := by
    obtain ⟨A, hA, C, hC, hw⟩ := w.control
    refine ⟨(fun n : ℕ => n - 1) ⁻¹' A, hA.preimage_pred, C * 2, mul_nonneg hC (by norm_num),
      fun n hn => ?_⟩
    calc w (n - 1) ≤ C * harmonic (n - 1) := hw (n - 1) hn
      _ ≤ C * (2 * harmonic n) := mul_le_mul_of_nonneg_left (harmonic_pred_le n) hC
      _ = (C * 2) * harmonic n := (mul_assoc _ _ _).symm

private abbrev V := ℕ →₀ ℂ

private abbrev B := lp (fun _ : ℕ => ℂ) ∞

private def weighted (w : Weight) : V →ₗ[ℂ] B :=
  Finsupp.linearCombination ℂ (fun n => lp.single ∞ n (w n : ℂ))

private lemma weighted_apply (w : Weight) (x : V) (n : ℕ) :
    weighted w x n = (w n : ℂ) * x n := by
  classical
  simp only [weighted, Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum,
    Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single n]
  · simp [mul_comm]
  · intro i hi hin
    rw [Pi.single_eq_of_ne (Ne.symm hin), mul_zero]
  · intro hn
    simp [Finsupp.notMem_support_iff.1 hn]

private lemma norm_weighted_single (w : Weight) (n : ℕ) :
    ‖weighted w (Finsupp.single n 1)‖ = w n := by
  rw [weighted, Finsupp.linearCombination_single, one_smul, lp.norm_single (by simp)]
  exact Complex.norm_of_nonneg (w.nonneg n)

private def embedding : V →ₗ[ℂ] (Weight → B) := LinearMap.pi weighted

local instance coefficientUniformSpace : UniformSpace V :=
  UniformSpace.comap embedding inferInstance

private lemma embedding_uniformInducing : IsUniformInducing embedding := ⟨rfl⟩

local instance coefficientUniformAddGroup : IsUniformAddGroup V :=
  embedding_uniformInducing.isUniformAddGroup embedding

local instance coefficientContinuousSMul : ContinuousSMul ℂ V := continuousSMul_induced embedding

private lemma embedding_injective : Function.Injective embedding := by
  intro x y h
  apply Finsupp.ext
  intro n
  have h' := congrArg (fun z : Weight → B => z baseWeight n) h
  simp only [embedding, LinearMap.pi_apply, weighted_apply] at h'
  exact mul_left_cancel₀ (by exact_mod_cast (harmonic_pos n).ne' : (harmonic n : ℂ) ≠ 0) h'

local instance coefficientT2Space : T2Space V :=
  (show IsEmbedding embedding from
    ⟨embedding_uniformInducing.isInducing, embedding_injective⟩).t2Space

private def seminorms (w : Weight) : Seminorm ℂ V := (normSeminorm ℂ B).comp (weighted w)

private lemma coefficientWithSeminorms : WithSeminorms seminorms := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  rw [embedding_uniformInducing.isInducing.nhds_eq_comap]
  rw [map_zero, nhds_pi, Filter.pi]
  simp only [Filter.comap_iInf, Filter.comap_comap]
  apply iInf_congr
  intro w
  change Filter.comap (weighted w) (𝓝 (0 : B)) = Filter.comap (seminorms w) (𝓝 (0 : ℝ))
  rw [← (comap_norm_nhds_zero : Filter.comap (norm : B → ℝ) (𝓝 0) = 𝓝 0)]
  rw [Filter.comap_comap]
  rfl

local instance coefficientRealModule : Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance coefficientScalarTower : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

local instance coefficientLocallyConvex : LocallyConvexSpace ℝ V :=
  coefficientWithSeminorms.toLocallyConvexSpace

private lemma finite_support_of_bounds (f : ℕ → ℂ)
    (hf : ∀ w : Weight, ∃ C : ℝ, ∀ n, ‖(w n : ℂ) * f n‖ ≤ C) :
    (Function.support f).Finite := by
  classical
  by_contra h
  obtain ⟨A, hAf, hAi, hAs⟩ := infinite_small_subset h
  let w := sparseWeight A hAs (fun n => ((n : ℝ) + 1) / ‖f n‖) (fun n => by positivity)
  obtain ⟨C, hC⟩ := hf w
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨n, hn, hNn⟩ := hAi.exists_gt N
  have hfn : f n ≠ 0 := hAf hn
  have heq : ‖(w n : ℂ) * f n‖ = (n : ℝ) + 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (w.nonneg n)]
    change A.indicator (fun k => ((k : ℝ) + 1) / ‖f k‖) n * ‖f n‖ = _
    rw [indicator_of_mem hn, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hfn)]
  have hbound := hC n
  rw [heq] at hbound
  have hcast : (N : ℝ) < (n : ℝ) := by exact_mod_cast hNn
  linarith

private lemma embedding_closed : IsClosed (range embedding) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hrel (w : Weight) (n : ℕ) :
      (harmonic n : ℂ) * y w n = (w n : ℂ) * y baseWeight n := by
    apply closure_minimal (t := {z : Weight → B |
      (harmonic n : ℂ) * z w n = (w n : ℂ) * z baseWeight n}) ?_ ?_ hy
    · rintro _ ⟨x, rfl⟩
      change (harmonic n : ℂ) * embedding x w n = (w n : ℂ) * embedding x baseWeight n
      simp only [embedding, LinearMap.pi_apply, weighted_apply]
      change (harmonic n : ℂ) * ((w n : ℂ) * x n) = (w n : ℂ) * ((harmonic n : ℂ) * x n)
      ring
    · apply isClosed_eq
      · exact continuous_const.mul
          ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) ∞ n).continuous.comp (continuous_apply w))
      · exact continuous_const.mul
          ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) ∞ n).continuous.comp (continuous_apply baseWeight))
  let f : ℕ → ℂ := fun n => y baseWeight n / (harmonic n : ℂ)
  have hyf (w : Weight) (n : ℕ) : y w n = (w n : ℂ) * f n := by
    have hn : (harmonic n : ℂ) ≠ 0 := by exact_mod_cast (harmonic_pos n).ne'
    apply (mul_left_cancel₀ hn)
    rw [hrel]
    dsimp [f]
    field_simp
  have hfin : (Function.support f).Finite := finite_support_of_bounds f (fun w =>
    ⟨‖y w‖, fun n => by rw [← hyf]; exact lp.norm_apply_le_norm (by simp) (y w) n⟩)
  let x : V := Finsupp.ofSupportFinite f hfin
  refine ⟨x, ?_⟩
  funext w
  apply lp.ext
  funext n
  exact (weighted_apply w x n).trans (hyf w n).symm

local instance coefficientCompleteSpace : CompleteSpace V :=
  embedding_uniformInducing.completeSpace embedding_closed.isComplete

private def forward : V →ₗ[ℂ] V := Finsupp.lmapDomain ℂ ℂ Nat.succ

private def backward : V →ₗ[ℂ] V := Finsupp.lcomapDomain Nat.succ Nat.succ_injective

private lemma forward_zero (x : V) : forward x 0 = 0 := by
  classical
  simp [forward, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply, Finsupp.sum]

private lemma forward_succ (x : V) (n : ℕ) : forward x (n + 1) = x n := by
  exact Finsupp.mapDomain_apply_of_injective Nat.succ_injective x n

private lemma backward_apply (x : V) (n : ℕ) : backward x n = x (n + 1) := rfl

private lemma norm_weighted_forward (w : Weight) (x : V) :
    ‖weighted w (forward x)‖ ≤ ‖weighted w.succ x‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro n
  cases n with
  | zero => simp [weighted_apply, forward_zero, norm_nonneg]
  | succ n =>
    rw [weighted_apply, forward_succ]
    simpa [weighted_apply, Weight.succ] using
      lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (weighted w.succ x) n

private lemma norm_weighted_backward (w : Weight) (x : V) :
    ‖weighted w (backward x)‖ ≤ ‖weighted w.pred x‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro n
  have h := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (weighted w.pred x) (n + 1)
  simpa [weighted_apply, backward_apply, Weight.pred] using h

private lemma forward_continuous : Continuous forward := by
  apply coefficientWithSeminorms.continuous_of_isBounded coefficientWithSeminorms
  intro w
  refine ⟨{w.succ}, 1, ?_⟩
  rw [one_smul, Finset.sup_singleton]
  exact norm_weighted_forward w

private lemma backward_continuous : Continuous backward := by
  apply coefficientWithSeminorms.continuous_of_isBounded coefficientWithSeminorms
  intro w
  refine ⟨{w.pred}, 1, ?_⟩
  rw [one_smul, Finset.sup_singleton]
  exact norm_weighted_backward w

private def jacobi : V →L[ℂ] V := ⟨forward + backward, forward_continuous.add backward_continuous⟩

private def pol (n : ℕ) : Polynomial ℂ := Polynomial.Chebyshev.S ℂ n

private lemma pol_zero : pol 0 = 1 := Polynomial.Chebyshev.S_zero ℂ

private lemma pol_one : pol 1 = Polynomial.X := Polynomial.Chebyshev.S_one ℂ

private lemma pol_add_two (n : ℕ) :
    pol (n + 2) = Polynomial.X * pol (n + 1) - pol n := by
  simp [pol]

private lemma degree_pol (n : ℕ) : (pol n).degree = n := by
  have hdeg : (2 * Polynomial.X : Polynomial ℂ).degree = 1 := by
    rw [← Polynomial.C_ofNat, Polynomial.degree_C_mul_X (by norm_num : (2 : ℂ) ≠ 0)]
  have h := congrArg Polynomial.degree (Polynomial.Chebyshev.S_comp_two_mul_X ℂ (n : ℤ))
  rw [Polynomial.degree_comp (by rw [hdeg]; exact zero_lt_one),
    Polynomial.Chebyshev.degree_U_natCast] at h
  simpa [hdeg, pol] using h

private def polSequence : Polynomial.Sequence ℂ := ⟨pol, degree_pol⟩

private def polBasis : Module.Basis ℕ ℂ (Polynomial ℂ) :=
  polSequence.basis (fun n =>
    isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 (polSequence.ne_zero n)))

private lemma polBasis_apply (n : ℕ) : polBasis n = pol n := by
  exact Polynomial.Sequence.basis_eq_self _ _ n

private def polynomialEquiv : V ≃ₗ[ℂ] Polynomial ℂ := polBasis.repr.symm

private lemma polynomialEquiv_single (n : ℕ) (c : ℂ) :
    polynomialEquiv (Finsupp.single n c) = c • pol n := by
  simp [polynomialEquiv, polBasis_apply]

private lemma forward_single (n : ℕ) (c : ℂ) :
    forward (Finsupp.single n c) = Finsupp.single (n + 1) c := by
  simp [forward]

private lemma backward_single_zero (c : ℂ) : backward (Finsupp.single 0 c) = 0 := by
  ext n
  simp [backward_apply]

private lemma backward_single_succ (n : ℕ) (c : ℂ) :
    backward (Finsupp.single (n + 1) c) = Finsupp.single n c := by
  ext k
  simp [backward_apply, Finsupp.single_apply]

private lemma polynomialEquiv_jacobi (x : V) :
    polynomialEquiv (jacobi x) = Polynomial.X * polynomialEquiv x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, mul_add]
  | single n c =>
    change polynomialEquiv (forward (Finsupp.single n c) + backward (Finsupp.single n c)) = _
    rw [map_add, forward_single, polynomialEquiv_single]
    cases n with
    | zero => simp [backward_single_zero, polynomialEquiv_single, pol_zero, pol_one]
    | succ n =>
      rw [backward_single_succ, polynomialEquiv_single, polynomialEquiv_single, pol_add_two]
      simp only [Polynomial.smul_eq_C_mul]
      ring

private lemma finite_weights_control (s : Finset Weight) :
    ∃ A : Set ℕ, Small A ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ∉ A, ∀ w ∈ s, w n ≤ C * harmonic n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, small_empty, 0, le_rfl, fun n hn w hw => by simp at hw⟩
  | insert w s hws ih =>
    obtain ⟨A, hA, C, hC, hs⟩ := ih
    obtain ⟨B, hB, D, hD, hw⟩ := w.control
    refine ⟨A ∪ B, hA.union hB, C + D, add_nonneg hC hD, ?_⟩
    intro n hn v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact (hw n (fun h => hn (Or.inr h))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (harmonic_nonneg n))
    · exact (hs n (fun h => hn (Or.inl h)) v hv).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (harmonic_nonneg n))

private lemma functional_control (f : V →ₗ[ℂ] ℂ) (hf : Continuous f) :
    ∃ A : Set ℕ, Small A ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ∉ A, ‖f (Finsupp.single n 1)‖ ≤ C * harmonic n := by
  obtain ⟨s, C, hC, hbound⟩ := Seminorm.bound_of_continuous coefficientWithSeminorms
    ((normSeminorm ℂ ℂ).comp f) (continuous_norm.comp hf)
  obtain ⟨A, hA, D, hD, hs⟩ := finite_weights_control s
  refine ⟨A, hA, C * D, mul_nonneg C.property hD, fun n hn => ?_⟩
  calc
    ‖f (Finsupp.single n 1)‖ ≤ (C : ℝ) * (s.sup seminorms) (Finsupp.single n 1) := hbound _
    _ ≤ (C : ℝ) * (D * harmonic n) := by
      apply mul_le_mul_of_nonneg_left _ C.property
      apply Seminorm.finset_sup_apply_le (mul_nonneg hD (harmonic_nonneg n))
      intro w hw
      change ‖weighted w (Finsupp.single n 1)‖ ≤ D * harmonic n
      rw [norm_weighted_single]
      exact hs n hn w hw
    _ = ((C : ℝ) * D) * harmonic n := (mul_assoc _ _ _).symm

private def evaluation (z : ℂ) : V →ₗ[ℂ] ℂ := (Polynomial.leval z).comp polynomialEquiv.toLinearMap

private lemma evaluation_single (z : ℂ) (n : ℕ) :
    evaluation z (Finsupp.single n 1) = (pol n).eval z := by
  change (polynomialEquiv (Finsupp.single n 1)).eval z = _
  rw [polynomialEquiv_single, one_smul]

private lemma pol_identity (z : ℂ) (n : ℕ) :
    (pol n).eval z ^ 2 + (pol (n + 1)).eval z ^ 2 -
      z * (pol n).eval z * (pol (n + 1)).eval z = 1 := by
  have h := congrArg (Polynomial.eval z) (Polynomial.Chebyshev.S_sq_add_S_sq ℂ (n : ℤ))
  simpa [pol] using h

private lemma pol_identity_bound (z : ℂ) (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hn : ‖(pol n).eval z‖ ≤ D) (hn' : ‖(pol (n + 1)).eval z‖ ≤ D) :
    1 ≤ (2 + ‖z‖) * D ^ 2 := by
  let a := (pol n).eval z
  let b := (pol (n + 1)).eval z
  have h : (1 : ℝ) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖z‖ * (‖a‖ * ‖b‖) := by
    calc
      (1 : ℝ) = ‖a ^ 2 + b ^ 2 - z * a * b‖ := by rw [pol_identity]; simp
      _ ≤ ‖a ^ 2 + b ^ 2‖ + ‖z * a * b‖ := norm_sub_le _ _
      _ ≤ (‖a ^ 2‖ + ‖b ^ 2‖) + ‖z * a * b‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖z‖ * (‖a‖ * ‖b‖) := by simp [norm_pow, mul_assoc]
  have ha : ‖a‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hb : ‖b‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn' 2
  have hab : ‖z‖ * (‖a‖ * ‖b‖) ≤ ‖z‖ * (D * D) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hn hn' (norm_nonneg b) hD) (norm_nonneg z)
  nlinarith

private lemma harmonic_tendsto : Tendsto harmonic atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma evaluation_not_continuous (z : ℂ) : ¬ Continuous (evaluation z) := by
  intro hc
  obtain ⟨A, hA, C, hC, hbound⟩ := functional_control (evaluation z) hc
  have ht : Tendsto (fun n => (2 + ‖z‖) * (C * harmonic n) ^ 2) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul ((tendsto_const_nhds.mul harmonic_tendsto).pow 2) using 1
    simp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨n, hnN, hn⟩ := (hA.union hA.preimage_succ).exists_ge_notMem N
  have hnA : n ∉ A := fun h => hn (Or.inl h)
  have hnA' : n + 1 ∉ A := fun h => hn (Or.inr h)
  have h₁ : ‖(pol n).eval z‖ ≤ C * harmonic n := by
    simpa only [evaluation_single] using hbound n hnA
  have h₂ : ‖(pol (n + 1)).eval z‖ ≤ C * harmonic n := by
    apply le_trans (by simpa only [evaluation_single] using hbound (n + 1) hnA')
    exact mul_le_mul_of_nonneg_left (harmonic_succ_le n) hC
  exact (not_lt_of_ge (pol_identity_bound z n (C * harmonic n)
    (mul_nonneg hC (harmonic_nonneg n)) h₁ h₂)) (hN n hnN)

private lemma polynomialEquiv_symm_X_mul (p : Polynomial ℂ) :
    polynomialEquiv.symm (Polynomial.X * p) = jacobi (polynomialEquiv.symm p) := by
  apply polynomialEquiv.injective
  simp [polynomialEquiv_jacobi]

private lemma invariant_mul (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M)
    (p : Polynomial ℂ) (hp : polynomialEquiv.symm p ∈ M) (q : Polynomial ℂ) :
    polynomialEquiv.symm (q * p) ∈ M := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.smul_eq_C_mul, map_smul]
    exact M.smul_mem a hp
  | add q r hq hr =>
    rw [add_mul, map_add]
    exact M.add_mem hq hr
  | monomial n a ih =>
    rw [show (Polynomial.C a * Polynomial.X ^ (n + 1)) * p =
      Polynomial.X * ((Polynomial.C a * Polynomial.X ^ n) * p) by ring,
      polynomialEquiv_symm_X_mul]
    exact hM _ ih

private def invariantIdeal (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M) :
    Ideal (Polynomial ℂ) where
  carrier := {p | polynomialEquiv.symm p ∈ M}
  zero_mem' := by simp
  add_mem' := fun hx hy => by simpa using M.add_mem hx hy
  smul_mem' := fun q p hp => invariant_mul M hM p hp q

private lemma mem_invariantIdeal (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M)
    (p : Polynomial ℂ) : p ∈ invariantIdeal M hM ↔ polynomialEquiv.symm p ∈ M := Iff.rfl

private lemma invariantIdeal_ne_bot (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M)
    (hbot : M ≠ ⊥) : invariantIdeal M hM ≠ ⊥ := by
  intro h
  apply hbot
  apply le_antisymm _ bot_le
  intro x hx
  have hx' : polynomialEquiv x ∈ invariantIdeal M hM := by
    simpa [mem_invariantIdeal] using hx
  rw [h, Submodule.mem_bot] at hx'
  exact (Submodule.mem_bot ℂ).2 (polynomialEquiv.injective (by simpa using hx'))

private lemma invariantIdeal_ne_top (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M)
    (htop : M ≠ ⊤) : invariantIdeal M hM ≠ ⊤ := by
  intro h
  apply htop
  apply top_unique
  intro x hx
  have hx' : polynomialEquiv x ∈ invariantIdeal M hM := by rw [h]; trivial
  simpa only [mem_invariantIdeal, LinearEquiv.symm_apply_apply] using hx'

private lemma invariantIdeal_map (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M) :
    M.map polynomialEquiv.toLinearMap = (invariantIdeal M hM).restrictScalars ℂ := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    change polynomialEquiv.symm (polynomialEquiv x) ∈ M
    simpa using hx
  · intro hp
    exact ⟨polynomialEquiv.symm p, hp, polynomialEquiv.apply_symm_apply p⟩

private lemma finite_quotient_invariant (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M)
    (hbot : M ≠ ⊥) : FiniteDimensional ℂ (V ⧸ M) := by
  let I := invariantIdeal M hM
  let p := Submodule.IsPrincipal.generator I
  have hp : p ≠ 0 := fun h => invariantIdeal_ne_bot M hM hbot
    ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).2 h)
  let : FiniteDimensional ℂ (Polynomial ℂ ⧸ Ideal.span {p}) :=
    (AdjoinRoot.powerBasisAux hp).finiteDimensional_of_finite
  have heq : Ideal.span ({p} : Set (Polynomial ℂ)) = I := Ideal.span_singleton_generator I
  let e₁ := Submodule.Quotient.equiv M (I.restrictScalars ℂ) polynomialEquiv
    (invariantIdeal_map M hM)
  let e₂ := Submodule.Quotient.restrictScalarsEquiv ℂ I
  let e₃ := (Submodule.quotEquivOfEq (Ideal.span {p}) I heq).restrictScalars ℂ
  exact (e₁.trans (e₂.trans e₃.symm)).symm.finiteDimensional

private lemma invariant_root (M : Submodule ℂ V) (hM : ∀ x ∈ M, jacobi x ∈ M)
    (hbot : M ≠ ⊥) (htop : M ≠ ⊤) : ∃ z : ℂ, M ≤ (evaluation z).ker := by
  let I := invariantIdeal M hM
  let p := Submodule.IsPrincipal.generator I
  have hp : p ≠ 0 := fun h => invariantIdeal_ne_bot M hM hbot
    ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).2 h)
  have hunit : ¬ IsUnit p := fun h => invariantIdeal_ne_top M hM htop
    (I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) h)
  have hdeg : 0 < p.degree := by
    have hge : (0 : WithBot ℕ) ≤ p.degree := Polynomial.zero_le_degree_iff.mpr hp
    exact lt_of_le_of_ne hge (fun h => hunit (Polynomial.isUnit_iff_degree_eq_zero.2 h.symm))
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  refine ⟨z, fun x hx => ?_⟩
  have hxI : polynomialEquiv x ∈ I := by
    change polynomialEquiv.symm (polynomialEquiv x) ∈ M
    simpa using hx
  obtain ⟨q, hq⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hxI
  change (polynomialEquiv x).eval z = 0
  rw [hq, Polynomial.eval_mul, hz, zero_mul]

private lemma invariant_subspaces (M : Submodule ℂ V) (hclosed : IsClosed (M : Set V))
    (hM : ∀ x ∈ M, jacobi x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  by_cases htop : M = ⊤
  · exact Or.inr htop
  exfalso
  let := finite_quotient_invariant M hM hbot
  obtain ⟨z, hz⟩ := invariant_root M hM hbot htop
  exact evaluation_not_continuous z ((evaluation z).continuous_of_isClosed_ker
    (Submodule.isClosed_mono_of_finiteDimensional_quotient hclosed hz))

end CountableDimNoInvariantSubspace

open CountableDimNoInvariantSubspace in
/-- Shkarin's Theorem 1.3: there exist a complete Hausdorff locally convex complex vector space
of countably infinite Hamel dimension and a continuous complex-linear operator on it with only
trivial closed invariant subspaces. Local convexity uses the restricted real scalar action.

Source: arXiv:1009.2644v1, Theorem 1.3, p. 1 (TeX `cdl.tex`, label `main`). -/
public theorem exists_complete_countableDim_noInvariantSubspaces :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module ℂ X) (_ : UniformSpace X),
      IsUniformAddGroup X ∧ ContinuousSMul ℂ X ∧ T2Space X ∧ CompleteSpace X ∧
      (letI : Module ℝ X := Module.restrictScalars ℝ ℂ X
       LocallyConvexSpace ℝ X) ∧
      Module.rank ℂ X = Cardinal.aleph0 ∧
      ∃ T : X →L[ℂ] X, ∀ M : Submodule ℂ X,
        IsClosed (M : Set X) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤ := by
  refine ⟨V, inferInstance, inferInstance, coefficientUniformSpace, coefficientUniformAddGroup,
    coefficientContinuousSMul, coefficientT2Space, coefficientCompleteSpace,
    coefficientLocallyConvex, ?_, jacobi, invariant_subspaces⟩
  simp [V]

end

end LocallyConvexSpace
