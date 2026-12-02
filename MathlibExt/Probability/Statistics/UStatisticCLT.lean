/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.UStatistic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Hoeffding's central limit theorem for U-statistics

For an i.i.d. sample from `μ` and a symmetric square-integrable kernel `h` of degree `m`,
`√n (U_n - θ)` converges in distribution to `N(0, m² σ₁²)`, where `θ = E h` and `σ₁² = Var h₁` is
the variance of the first Hoeffding projection `h₁`.

The samples of all sizes are realized on one probability space, the infinite product `μ^ℕ`, as
the first `n` coordinates. There `√n (Ĥ_n - θ)`, for the Hájek projection `Ĥ_n`, is `m` times the
normalized sum of the i.i.d. terms `h₁(Xₖ) - θ`, which converges in distribution to
`N(0, m² σ₁²)` by the central limit theorem. The remainder `√n (U_n - Ĥ_n)` tends to `0` in `L²`
(`tendsto_mul_integral_sq_uStatistic_sub_hajekProjection`), hence in probability, and Slutsky's
theorem concludes. A kernel of degree `0` and a degenerate kernel (`σ₁² = 0`) need no separate
argument: the limit is then the point mass at `0`.

## Main result

* `ProbabilityTheory.NormalTheoryWanted.tendstoInDistribution_uStatistic`.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*, Ann. Math.
  Statist. 19 (1948), 293–325, §7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ProbabilityTheory.UStatisticCLT

variable {α : Type*} [MeasurableSpace α]

/-- Reading finitely many distinct coordinates of an i.i.d. sequence gives an i.i.d. sample. -/
private theorem measurePreserving_infinitePi_comp (μ : Measure α) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {e : ι → ℕ} (he : Function.Injective e) :
    MeasurePreserving (fun ω : ℕ → α => fun i => ω (e i))
      (Measure.infinitePi fun _ => μ) (Measure.pi fun _ : ι => μ) where
  measurable := by fun_prop
  map_eq := by
    rw [Measure.map_infinitePi_infinitePi_of_inj he, Measure.infinitePi_eq_pi]

private theorem measurePreserving_comp_embedding (μ : Measure α) [IsProbabilityMeasure μ]
    {m n : ℕ} (f : Fin m ↪ Fin n) :
    MeasurePreserving (fun x : Fin n → α => x ∘ f)
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  have hf : Measurable fun x : Fin n → α => x ∘ f :=
    Measurable.of_eval fun j => measurable_pi_apply (f j)
  have h₁ := measurePreserving_infinitePi_comp μ (Fin.val_injective (n := n))
  have h₂ := measurePreserving_infinitePi_comp μ ((Fin.val_injective (n := n)).comp f.injective)
  refine ⟨hf, ?_⟩
  rw [← h₁.map_eq, Measure.map_map hf h₁.measurable]
  exact h₂.map_eq

private theorem integral_comp_measurePreserving {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {P : Measure X} {Q : Measure Y} {Φ : X → Y}
    (hΦ : MeasurePreserving Φ P Q) {F : Y → ℝ} (hF : AEStronglyMeasurable F Q) :
    ∫ x, F (Φ x) ∂P = ∫ y, F y ∂Q := by
  rw [← integral_map hΦ.aemeasurable (hΦ.map_eq.symm ▸ hF), hΦ.map_eq]

private theorem memLp_uStatistic (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    {h : (Fin m → α) → ℝ} (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    MemLp (uStatistic h) 2 (Measure.pi fun _ : Fin n => μ) := by
  have hfun : uStatistic h = fun x : Fin n → α =>
      (∑ f : Fin m ↪ Fin n, h (x ∘ f)) * ((n.descFactorial m : ℝ)⁻¹) := by
    funext x
    rw [uStatistic, div_eq_mul_inv]
  rw [hfun]
  exact (memLp_finsetSum Finset.univ fun f _ =>
    hh.comp_measurePreserving (measurePreserving_comp_embedding μ f)).mul_const _

/-- The first Hoeffding projection of a square-integrable kernel of any degree is
square-integrable; for degree `0` it is constant. -/
private theorem memLp_hoeffdingProj_one_of_memLp (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} {h : (Fin m → α) → ℝ} (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    MemLp (hoeffdingProj μ h 1) 2 (Measure.pi fun _ : Fin 1 => μ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, rfl⟩ : ∃ a, h = fun _ => a :=
      ⟨h Fin.elim0, funext fun y => congrArg h (Subsingleton.elim _ _)⟩
    have he : hoeffdingProj μ (fun _ : Fin 0 → α => a) 1 = fun _ => a := by
      funext y
      simp [hoeffdingProj]
    rw [he]
    exact memLp_const a
  · exact memLp_hoeffdingProj_one μ hm hh

private theorem memLp_hajekProjection (μ : Measure α) [IsProbabilityMeasure μ] {m n : ℕ}
    {h : (Fin m → α) → ℝ} (hsymm : ∀ (σ : Equiv.Perm (Fin m)) y, h (y ∘ σ) = h y)
    (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    MemLp (hajekProjection μ h) 2 (Measure.pi fun _ : Fin n => μ) := by
  have hG := memLp_hoeffdingProj_one_of_memLp μ hh
  have hfun : hajekProjection μ h = fun x : Fin n → α => (∫ y, h y ∂(Measure.pi fun _ => μ)) +
      (m : ℝ) / n * ∑ i, (hoeffdingProj μ h 1 (fun _ => x i) -
        ∫ y, h y ∂(Measure.pi fun _ => μ)) := by
    funext x
    exact hajekProjection_eq_of_symm μ hsymm x
  have hterm (i : Fin n) : MemLp (fun x : Fin n → α => hoeffdingProj μ h 1 (fun _ => x i) -
      ∫ y, h y ∂(Measure.pi fun _ => μ)) 2 (Measure.pi fun _ => μ) := by
    let g : Fin 1 ↪ Fin n := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩
    exact (hG.comp_measurePreserving (measurePreserving_comp_embedding μ g)).sub (memLp_const _)
  have hsum : MemLp (fun x : Fin n → α => ∑ i, (hoeffdingProj μ h 1 (fun _ => x i) -
      ∫ y, h y ∂(Measure.pi fun _ => μ))) 2 (Measure.pi fun _ => μ) :=
    memLp_finsetSum _ fun i _ => hterm i
  rw [hfun]
  exact (memLp_const _).add (hsum.const_mul _)

/-- Convergence in distribution transfers from a common probability space back to the sample
spaces when each sample is a measure-preserving image of the common space. -/
private theorem tendstoInDistribution_of_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)]
    {ν : (n : ℕ) → Measure (β n)} [∀ n, IsProbabilityMeasure (ν n)]
    {r : (n : ℕ) → Ω → β n} (hr : ∀ n, MeasurePreserving (r n) P (ν n))
    {X : (n : ℕ) → β n → ℝ} (hX : ∀ n, AEMeasurable (X n) (ν n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω => X n (r n ω)) atTop Z (fun _ => P) P') :
    TendstoInDistribution X atTop Z ν P' where
  forall_aemeasurable := hX
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr fun n => Subtype.ext ?_
    change P.map (fun ω => X n (r n ω)) = (ν n).map (X n)
    rw [← (hr n).map_eq,
      AEMeasurable.map_map_of_aemeasurable ((hr n).map_eq ▸ hX n) (hr n).aemeasurable]
    rfl

/-- Convergence in distribution only sees the law of the limit. -/
private theorem tendstoInDistribution_of_map_eq {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)]
    {ν : (n : ℕ) → Measure (β n)} [∀ n, IsProbabilityMeasure (ν n)] {X : (n : ℕ) → β n → ℝ}
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω''] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {P'' : Measure Ω''} [IsProbabilityMeasure P''] {Z : Ω' → ℝ}
    {Z' : Ω'' → ℝ} (h : TendstoInDistribution X atTop Z ν P') (hZ' : AEMeasurable Z' P'')
    (heq : P'.map Z = P''.map Z') :
    TendstoInDistribution X atTop Z' ν P'' where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hZ'
  tendsto := by
    have he : (⟨P''.map Z', inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P'.map Z, inferInstance⟩ := Subtype.ext heq.symm
    rw [he]
    exact h.tendsto

/-- Markov's inequality for the second moment, along a sequence: `L²` convergence to `0` gives
convergence in probability. -/
private theorem tendstoInMeasure_zero_of_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hY : ∀ n, MemLp (Y n) 2 P)
    (h : Tendsto (fun n => ∫ ω, Y n ω ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h.div_const (ε ^ 2)) (fun n => measureReal_nonneg) fun n => ?_
  have hset : {ω | ε ≤ ‖Y n ω - (0 : Ω → ℝ) ω‖} = {ω | ε ^ 2 ≤ Y n ω ^ 2} := by
    ext ω
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq]
    rw [← sq_abs (Y n ω), sq_le_sq₀ hε.le (abs_nonneg _)]
  rw [hset, le_div_iff₀ hε2, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _)
    (hY n).integrable_sq _

end ProbabilityTheory.UStatisticCLT

open MeasureTheory ProbabilityTheory Real
open ProbabilityTheory.UStatisticCLT

namespace ProbabilityTheory.NormalTheoryWanted

/-- **Hoeffding's central limit theorem** (1948, §7): for an i.i.d. sample from `μ` and a
symmetric square-integrable kernel `h` of degree `m`, `√n (U_n - θ)` converges in distribution
to `N(0, m² σ₁²)`, where `θ = E h` and `σ₁² = Var h₁`. -/
theorem tendstoInDistribution_uStatistic {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ} {h : (Fin m → α) → ℝ}
    (hsymm : ∀ (σ : Equiv.Perm (Fin m)) y, h (y ∘ σ) = h y)
    (hh : MemLp h 2 (Measure.pi fun _ => μ)) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) =>
        √n * (uStatistic h x - ∫ y, h y ∂(Measure.pi fun _ => μ)))
      Filter.atTop id (fun n => Measure.pi fun _ : Fin n => μ)
      (gaussianReal 0
        ((m : ℝ) ^ 2 * Var[hoeffdingProj μ h 1; Measure.pi fun _ : Fin 1 => μ]).toNNReal) := by
  set θ := ∫ y, h y ∂(Measure.pi fun _ => μ)
  set v := Var[hoeffdingProj μ h 1; Measure.pi fun _ : Fin 1 => μ] with hv
  set P : Measure (ℕ → α) := Measure.infinitePi fun _ => μ
  -- The first `n` coordinates of the i.i.d. sequence form the sample of size `n`.
  have hr (n : ℕ) : MeasurePreserving (fun ω : ℕ → α => fun i : Fin n => ω i) P
      (Measure.pi fun _ => μ) := measurePreserving_infinitePi_comp μ Fin.val_injective
  -- The `k`-th coordinate, as a sample of size one.
  have hφ (k : ℕ) : MeasurePreserving (fun ω : ℕ → α => fun _ : Fin 1 => ω k) P
      (Measure.pi fun _ => μ) :=
    measurePreserving_infinitePi_comp μ (e := fun _ : Fin 1 => k) fun a b _ => Subsingleton.elim a b
  -- A measurable version `g` of the first projection, and the i.i.d. terms `g(Xₖ)`.
  have hG := memLp_hoeffdingProj_one_of_memLp μ hh
  set g := hG.aestronglyMeasurable.mk (hoeffdingProj μ h 1)
  have hgm : Measurable g := hG.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hGg : hoeffdingProj μ h 1 =ᵐ[Measure.pi fun _ : Fin 1 => μ] g :=
    hG.aestronglyMeasurable.ae_eq_mk
  set X : ℕ → (ℕ → α) → ℝ := fun k ω => g (fun _ => ω k)
  have hXm (k : ℕ) : Measurable (X k) := hgm.comp (hφ k).measurable
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ a => g fun _ => a)
      fun _ => hgm.comp (Measurable.of_eval fun _ => measurable_id)
  have hlaw (k : ℕ) : P.map (X k) = (Measure.pi fun _ : Fin 1 => μ).map g := by
    rw [← (hφ k).map_eq, Measure.map_map hgm (hφ k).measurable]
    rfl
  have hident (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(hXm k).aemeasurable, (hXm 0).aemeasurable, by rw [hlaw, hlaw]⟩
  have hX0 : MemLp (X 0) 2 P := (hG.ae_eq hGg).comp_measurePreserving (hφ 0)
  have hvar : Var[X 0; P] = v := by
    rw [(hφ 0).variance_fun_comp hgm.aemeasurable, hv, variance_congr hGg]
  have hmean : P[X 0] = θ := by
    rw [integral_comp_measurePreserving (hφ 0) hgm.aestronglyMeasurable,
      ← integral_congr_ae hGg, integral_hoeffdingProj_one μ hh]
  -- The central limit theorem for the projection terms, scaled by `m`.
  have hclt := (tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id hX0 hindep
    hident).continuous_comp (g := fun x : ℝ => (m : ℝ) * x) (continuous_const.mul continuous_id)
  have hproj : TendstoInDistribution
      (fun (n : ℕ) ω => (m : ℝ) * ((√n)⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))) atTop id
      (fun _ => P) (gaussianReal 0 ((m : ℝ) ^ 2 * v).toNNReal) := by
    refine tendstoInDistribution_of_map_eq hclt aemeasurable_id ?_
    rw [Measure.map_id, Function.comp_id, gaussianReal_map_const_mul, mul_zero, hvar,
      Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_of_nonneg (sq_nonneg _)]
  -- The statistic on the common space, and its a.e. agreement with the projection plus the
  -- scaled projection remainder.
  set D : (n : ℕ) → (Fin n → α) → ℝ := fun n x => √n * (uStatistic h x - hajekProjection μ h x)
    with hD
  have hDm (n : ℕ) : MemLp (D n) 2 (Measure.pi fun _ : Fin n => μ) :=
    ((memLp_uStatistic μ hh).sub (memLp_hajekProjection μ hsymm hh)).const_mul _
  have hae : ∀ᵐ ω ∂P, ∀ k, hoeffdingProj μ h 1 (fun _ => ω k) = X k ω :=
    ae_all_iff.2 fun k => (hφ k).quasiMeasurePreserving.ae_eq_comp hGg
  have hsplit : ∀ᶠ n : ℕ in atTop,
      (fun ω => √(n : ℝ) * (uStatistic h (fun i : Fin n => ω i) - θ)) -
          (fun ω => (m : ℝ) * ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0]))) =ᵐ[P]
        fun ω => D n (fun i : Fin n => ω i) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [hae] with ω hω
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hs : √(n : ℝ) * √n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hs0 : √(n : ℝ) ≠ 0 := by positivity
    have hsum : ∑ k ∈ Finset.range n, X k ω =
        ∑ i : Fin n, hoeffdingProj μ h 1 (fun _ => ω i) := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun i _ => (hω i).symm
    simp only [Pi.sub_apply, hD]
    rw [hajekProjection_eq_of_symm μ hsymm, hsum, hmean, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    linear_combination (↑m * (∑ i : Fin n, hoeffdingProj μ h 1 fun _ => ω ↑i) - ↑m * ↑n * θ) * hs
  have hrem : TendstoInMeasure P (fun n ω => D n (fun i : Fin n => ω i)) atTop 0 := by
    refine tendstoInMeasure_zero_of_integral_sq (fun n => (hDm n).comp_measurePreserving (hr n)) ?_
    have hint (n : ℕ) : ∫ ω, D n (fun i : Fin n => ω i) ^ 2 ∂P =
        (n : ℝ) * ∫ x, (uStatistic h x - hajekProjection μ h x) ^ 2
          ∂(Measure.pi fun _ : Fin n => μ) := by
      rw [integral_comp_measurePreserving (hr n) (F := fun x => D n x ^ 2)
          ((hDm n).aestronglyMeasurable.pow 2),
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hD]
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hint]
    exact tendsto_mul_integral_sq_uStatistic_sub_hajekProjection μ hsymm hh
  have hU (n : ℕ) : AEMeasurable (fun x : Fin n → α => √n * (uStatistic h x - θ))
      (Measure.pi fun _ => μ) :=
    (((memLp_uStatistic μ hh).aestronglyMeasurable.aemeasurable).sub_const θ).const_mul _
  have hUP (n : ℕ) : AEMeasurable
      (fun ω : ℕ → α => √(n : ℝ) * (uStatistic h (fun i : Fin n => ω i) - θ)) P := by
    have hUn := hU n
    rw [← (hr n).map_eq] at hUn
    exact hUn.comp_aemeasurable (hr n).aemeasurable
  have hXY : TendstoInMeasure P
      ((fun (n : ℕ) ω => √(n : ℝ) * (uStatistic h (fun i : Fin n => ω i) - θ)) -
        fun (n : ℕ) ω => (m : ℝ) * ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * P[X 0])))
      atTop 0 :=
    hrem.congr' (hsplit.mono fun n hn => hn.symm) EventuallyEq.rfl
  have hfinal := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (n : ℕ) (ω : ℕ → α) => √(n : ℝ) * (uStatistic h (fun i : Fin n => ω i) - θ)) id hproj
    hXY hUP
  exact tendstoInDistribution_of_measurePreserving hr hU hfinal

end ProbabilityTheory.NormalTheoryWanted
