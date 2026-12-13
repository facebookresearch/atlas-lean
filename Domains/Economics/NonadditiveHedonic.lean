/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The worker side of a competitive hedonic equilibrium with nonadditive heterogeneity

Jobs carry a scalar attribute `z` from a compact set `Z`, paid by an equilibrium wage function
`P`. A worker with observed characteristics `x ∈ X ⊆ ℝⁿ` and a scalar unobserved term `ε ∈ E`,
independent of `x` and distributed with densities `f_x` and `f_ε`, chooses `z ∈ Z` to maximize
`P z - U z x ε`. When every worker has a unique interior optimum and `U_zε < 0`, the supply
function `s x ε` satisfies the first-order condition `P_z (s x ε) = U_z (s x ε) x ε` and is
strictly increasing in `ε`. The data of a single market are `P` and the joint law of `(z, x)`.

## Main definitions

* `workerSide`: the supply function and the data of the market, with their properties.

## Implementation notes

* `WorkerModel` collects the primitives and the assumptions; its supply function `supply` is the
  maximizer, and `0` off `X × E`.
* Strict monotonicity comes from the optimality of `s x ε₁` and `s x ε₂` and the first-order
  condition: since `U_z` is strictly decreasing in `ε`, `z ↦ U z x ε₁ - U z x ε₂` is strictly
  increasing for `ε₁ < ε₂`.
* The supply function is continuous on `X × E`, as the maximizer is unique, so the joint law of
  `(z, x)` is the image of the law of `(x, ε)`.

## References

* J. J. Heckman, R. L. Matzkin and L. Nesheim, *Nonparametric identification and estimation of
  nonadditive hedonic models*, Econometrica 78(5) (2010), 1569–1591, Section 2.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace Domains.Economics.NonadditiveHedonic

variable {n : ℕ}

-- The primitives of the worker side and the assumptions on them.
@[nolint docBlame]
structure WorkerModel (n : ℕ) where
  Z : Set ℝ
  X : Set (Fin n → ℝ)
  E : Set ℝ
  P : ℝ → ℝ
  U : ℝ → (Fin n → ℝ) → ℝ → ℝ
  fx : (Fin n → ℝ) → ℝ
  fε : ℝ → ℝ
  isCompact_Z : IsCompact Z
  isCompact_X : IsCompact X
  isCompact_E : IsCompact E
  contDiffOn_P : ContDiffOn ℝ 2 P Z
  contDiff_U : ContDiff ℝ 2 fun q : ℝ × (Fin n → ℝ) × ℝ => U q.1 q.2.1 q.2.2
  differentiableOn_fx : DifferentiableOn ℝ fx X
  differentiableOn_fε : DifferentiableOn ℝ fε E
  pos_fx : ∀ x ∈ X, 0 < fx x
  pos_fε : ∀ ε ∈ E, 0 < fε ε
  integral_fx : ∫ x in X, fx x = 1
  integral_fε : ∫ ε in E, fε ε = 1
  existsUnique_isMaxOn : ∀ x ∈ X, ∀ ε ∈ E, ∃! z, z ∈ Z ∧ IsMaxOn (fun z => P z - U z x ε) Z z
  mem_interior_of_isMaxOn : ∀ x ∈ X, ∀ ε ∈ E, ∀ z ∈ Z,
    IsMaxOn (fun z => P z - U z x ε) Z z → z ∈ interior Z
  mixedDeriv_neg : ∀ z, ∀ x ∈ X, ∀ ε, deriv (fun e => deriv (fun z => U z x e) z) ε < 0

attribute [nolint docBlame] WorkerModel.Z WorkerModel.X WorkerModel.E WorkerModel.P WorkerModel.U
  WorkerModel.fx WorkerModel.fε WorkerModel.isCompact_Z WorkerModel.isCompact_X
  WorkerModel.isCompact_E WorkerModel.contDiffOn_P WorkerModel.contDiff_U
  WorkerModel.differentiableOn_fx WorkerModel.differentiableOn_fε WorkerModel.pos_fx
  WorkerModel.pos_fε WorkerModel.integral_fx WorkerModel.integral_fε
  WorkerModel.existsUnique_isMaxOn WorkerModel.mem_interior_of_isMaxOn WorkerModel.mixedDeriv_neg

-- The partial derivative in the first coordinate of a differentiable function of `(z, x, ε)`.
private theorem hasDerivAt_comp_fst {H : ℝ × (Fin n → ℝ) × ℝ → ℝ} (hH : Differentiable ℝ H) (z : ℝ)
    (x : Fin n → ℝ) (ε : ℝ) : HasDerivAt (fun z => H (z, x, ε)) (fderiv ℝ H (z, x, ε) (1, 0)) z :=
  (hH _).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z (x, ε)))

-- The partial derivative in the last coordinate of a differentiable function of `(z, x, ε)`.
private theorem hasDerivAt_comp_snd_snd {H : ℝ × (Fin n → ℝ) × ℝ → ℝ} (hH : Differentiable ℝ H)
    (z : ℝ) (x : Fin n → ℝ) (ε : ℝ) :
    HasDerivAt (fun e => H (z, x, e)) (fderiv ℝ H (z, x, ε) (0, 0, 1)) ε :=
  (hH _).hasFDerivAt.comp_hasDerivAt ε
    ((hasDerivAt_const ε z).prodMk ((hasDerivAt_const ε x).prodMk (hasDerivAt_id ε)))

-- The mean value theorem between two distinct points in either order.
private theorem exists_mul_eq_sub_of_ne {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hf : ∀ c ∈ uIcc a b, HasDerivAt f (f' c) c) : ∃ c ∈ uIcc a b, f' c * (b - a) = f b - f a := by
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun t ht => (hf t (Icc_subset_uIcc ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
    refine ⟨c, Icc_subset_uIcc (Ioo_subset_Icc_self hc), ?_⟩
    rw [hfc]
    field_simp [sub_ne_zero.2 hab.symm]
  · obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun t ht => (hf t (Icc_subset_uIcc' ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (Icc_subset_uIcc' (Ioo_subset_Icc_self ht)))
    refine ⟨c, Icc_subset_uIcc' (Ioo_subset_Icc_self hc), ?_⟩
    rw [hfc]
    field_simp [sub_ne_zero.2 hab]
    ring

namespace WorkerModel

variable (W : WorkerModel n)

-- The joint law of `(x, ε)`: independent, with densities `f_x` on `X` and `f_ε` on `E`.
@[nolint docBlame]
noncomputable def workerLaw : Measure ((Fin n → ℝ) × ℝ) :=
  ((volume.restrict W.X).withDensity fun x => ENNReal.ofReal (W.fx x)).prod
    ((volume.restrict W.E).withDensity fun ε => ENNReal.ofReal (W.fε ε))

-- The supply function: the optimal attribute of the worker `(x, ε)`, and `0` off `X × E`.
@[nolint docBlame]
noncomputable def supply (x : Fin n → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact if h : x ∈ W.X ∧ ε ∈ W.E then (W.existsUnique_isMaxOn x h.1 ε h.2).exists.choose else 0

theorem supply_spec {x : Fin n → ℝ} {ε : ℝ} (hx : x ∈ W.X) (hε : ε ∈ W.E) :
    W.supply x ε ∈ W.Z ∧ IsMaxOn (fun z => W.P z - W.U z x ε) W.Z (W.supply x ε) := by
  have h : x ∈ W.X ∧ ε ∈ W.E := ⟨hx, hε⟩
  have hs : W.supply x ε = (W.existsUnique_isMaxOn x hx ε hε).exists.choose := by
    unfold supply
    exact dite_eq_left_of_eq_true (eq_true h)
  rw [hs]
  exact (W.existsUnique_isMaxOn x hx ε hε).exists.choose_spec

theorem eq_supply {x : Fin n → ℝ} {ε z : ℝ} (hx : x ∈ W.X) (hε : ε ∈ W.E) (hz : z ∈ W.Z)
    (hmax : IsMaxOn (fun z => W.P z - W.U z x ε) W.Z z) : z = W.supply x ε :=
  (W.existsUnique_isMaxOn x hx ε hε).unique ⟨hz, hmax⟩ (W.supply_spec hx hε)

theorem supply_mem_interior {x : Fin n → ℝ} {ε : ℝ} (hx : x ∈ W.X) (hε : ε ∈ W.E) :
    W.supply x ε ∈ interior W.Z :=
  W.mem_interior_of_isMaxOn x hx ε hε _ (W.supply_spec hx hε).1 (W.supply_spec hx hε).2

theorem contDiff_U_z (x : Fin n → ℝ) (ε : ℝ) : ContDiff ℝ 2 fun z => W.U z x ε :=
  W.contDiff_U.comp (contDiff_id.prodMk (contDiff_const (c := (x, ε))))

-- The first-order condition at the optimum.
theorem deriv_sub_deriv_supply {x : Fin n → ℝ} {ε : ℝ} (hx : x ∈ W.X) (hε : ε ∈ W.E) :
    deriv W.P (W.supply x ε) - deriv (fun z => W.U z x ε) (W.supply x ε) = 0 := by
  have hnhds : W.Z ∈ 𝓝 (W.supply x ε) := mem_interior_iff_mem_nhds.1 (W.supply_mem_interior hx hε)
  have hP : DifferentiableAt ℝ W.P (W.supply x ε) :=
    (W.contDiffOn_P.contDiffAt hnhds).differentiableAt (by norm_num)
  have hU : DifferentiableAt ℝ (fun z => W.U z x ε) (W.supply x ε) :=
    (W.contDiff_U_z x ε).differentiable (by norm_num) _
  have h0 := ((W.supply_spec hx hε).2.isLocalMax hnhds).deriv_eq_zero
  rwa [show (fun z => W.P z - W.U z x ε) = W.P - fun z => W.U z x ε from rfl,
    deriv_sub hP hU] at h0

theorem strictAnti_deriv_U {x : Fin n → ℝ} (hx : x ∈ W.X) (z : ℝ) :
    StrictAnti fun ε => deriv (fun z => W.U z x ε) z :=
  strictAnti_of_deriv_neg fun ε => W.mixedDeriv_neg z x hx ε

theorem strictMonoOn_supply {x : Fin n → ℝ} (hx : x ∈ W.X) : StrictMonoOn (W.supply x) W.E := by
  intro ε₁ h₁ ε₂ h₂ h12
  obtain ⟨hZ₁, hmax₁⟩ := W.supply_spec hx h₁
  obtain ⟨hZ₂, hmax₂⟩ := W.supply_spec hx h₂
  have hg : StrictMono fun z => W.U z x ε₁ - W.U z x ε₂ := by
    refine strictMono_of_deriv_pos fun z => ?_
    rw [show (fun z => W.U z x ε₁ - W.U z x ε₂) =
        (fun z => W.U z x ε₁) - fun z => W.U z x ε₂ from rfl,
      deriv_sub ((W.contDiff_U_z x ε₁).differentiable (by norm_num) z)
        ((W.contDiff_U_z x ε₂).differentiable (by norm_num) z)]
    exact sub_pos.2 (W.strictAnti_deriv_U hx z h12)
  have hle : W.supply x ε₁ ≤ W.supply x ε₂ := by
    by_contra hlt
    have h := hg (not_le.1 hlt)
    have a := isMaxOn_iff.1 hmax₁ _ hZ₂
    have b := isMaxOn_iff.1 hmax₂ _ hZ₁
    simp only at h a b
    linarith
  refine lt_of_le_of_ne hle fun heq => ?_
  have f1 := W.deriv_sub_deriv_supply hx h₁
  have f2 := W.deriv_sub_deriv_supply hx h₂
  rw [← heq] at f2
  have := W.strictAnti_deriv_U hx (W.supply x ε₁) h12
  linarith

-- The maximizer is unique, so it depends continuously on the worker.
theorem continuousOn_supply :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ => W.supply p.1 p.2) (W.X ×ˢ W.E) := by
  intro p₀ hp₀
  apply W.isCompact_Z.tendsto_nhds_of_unique_mapClusterPt
  · exact eventually_nhdsWithin_of_forall fun p hp => (W.supply_spec hp.1 hp.2).1
  · intro y hyZ hy
    refine W.eq_supply hp₀.1 hp₀.2 hyZ (isMaxOn_iff.2 fun z hz => ?_)
    have hcU : Continuous fun q : ℝ × (Fin n → ℝ) × ℝ => W.U q.1 q.2.1 q.2.2 :=
      W.contDiff_U.continuous
    let Φ : ℝ × ((Fin n → ℝ) × ℝ) → ℝ :=
      fun q => (W.P q.1 - W.U q.1 q.2.1 q.2.2) - (W.P z - W.U z q.2.1 q.2.2)
    have hΦ : ContinuousOn Φ (W.Z ×ˢ univ) := by
      refine ((W.contDiffOn_P.continuousOn.comp continuousOn_fst
        fun q (hq : q ∈ W.Z ×ˢ (univ : Set ((Fin n → ℝ) × ℝ))) => hq.1).sub
        hcU.continuousOn).sub (continuousOn_const.sub ?_)
      exact (hcU.comp (continuous_const.prodMk continuous_snd)).continuousOn
    have hC : IsClosed ((W.Z ×ˢ univ) ∩ Φ ⁻¹' Ici 0) :=
      hΦ.preimage_isClosed_of_isClosed (W.isCompact_Z.isClosed.prod isClosed_univ) isClosed_Ici
    have hev : ∀ᶠ p in 𝓝[W.X ×ˢ W.E] p₀,
        (W.supply p.1 p.2, p) ∈ (W.Z ×ˢ univ) ∩ Φ ⁻¹' Ici 0 := by
      refine eventually_nhdsWithin_of_forall fun p hp =>
        ⟨⟨(W.supply_spec hp.1 hp.2).1, trivial⟩, ?_⟩
      have := isMaxOn_iff.1 (W.supply_spec hp.1 hp.2).2 z hz
      simp only [mem_preimage, mem_Ici, Φ]
      linarith
    have hcl : MapClusterPt (y, p₀) (𝓝[W.X ×ˢ W.E] p₀) fun p => (W.supply p.1 p.2, p) := by
      rw [mapClusterPt_iff_frequently]
      intro N hN
      obtain ⟨V, hV, T, hT, hVT⟩ := mem_nhds_prod_iff.1 hN
      have h1 : ∃ᶠ p in 𝓝[W.X ×ˢ W.E] p₀, W.supply p.1 p.2 ∈ V := hy.frequently hV
      have h2 : ∀ᶠ p in 𝓝[W.X ×ˢ W.E] p₀, p ∈ T := mem_nhdsWithin_of_mem_nhds hT
      exact (h1.and_eventually h2).mono fun p hp => hVT ⟨hp.1, hp.2⟩
    have hmem := hC.closure_subset
      (mem_closure_iff_clusterPt.2 (ClusterPt.mono hcl (tendsto_principal.2 hev)))
    simp only [mem_inter_iff, mem_preimage, mem_Ici, Φ] at hmem
    linarith [hmem.2]

-- Where the denominator `P_zz - U_zz` is nonzero, the supply function is differentiable in `ε`
-- with derivative `U_zε / (P_zz - U_zz)`.
theorem hasDerivAt_supply {x : Fin n → ℝ} {ε₀ : ℝ} (hx : x ∈ W.X) (hε₀ : ε₀ ∈ interior W.E)
    (hD : deriv (deriv W.P) (W.supply x ε₀) -
      deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀) ≠ 0) :
    HasDerivAt (W.supply x)
      (deriv (fun e => deriv (fun z => W.U z x e) (W.supply x ε₀)) ε₀ /
        (deriv (deriv W.P) (W.supply x ε₀) -
          deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀))) ε₀ := by
  set f := W.supply x with hf
  set s₀ := f ε₀ with hs₀def
  have hE : W.E ∈ 𝓝 ε₀ := mem_interior_iff_mem_nhds.1 hε₀
  have hε₀E : ε₀ ∈ W.E := interior_subset hε₀
  have hŨ : Differentiable ℝ fun q : ℝ × (Fin n → ℝ) × ℝ => W.U q.1 q.2.1 q.2.2 :=
    W.contDiff_U.differentiable (by norm_num)
  set G : ℝ × (Fin n → ℝ) × ℝ → ℝ :=
    fun q => fderiv ℝ (fun q : ℝ × (Fin n → ℝ) × ℝ => W.U q.1 q.2.1 q.2.2) q (1, 0) with hGdef
  have hG : ContDiff ℝ 1 G :=
    (W.contDiff_U.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hUz : ∀ z e, deriv (fun z => W.U z x e) z = G (z, x, e) := fun z e =>
    (hasDerivAt_comp_fst hŨ z x e).deriv
  have hUz₁ : ∀ e, (fun z => deriv (fun z' => W.U z' x e) z) = fun z => G (z, x, e) :=
    fun e => funext fun z => hUz z e
  have hUz₂ : ∀ z, (fun e => deriv (fun z' => W.U z' x e) z) = fun e => G (z, x, e) :=
    fun z => funext fun e => hUz z e
  set Gz : ℝ → ℝ → ℝ := fun z e => fderiv ℝ G (z, x, e) (1, 0) with hGzdef
  set Ge : ℝ → ℝ → ℝ := fun z e => fderiv ℝ G (z, x, e) (0, 0, 1) with hGedef
  have hcGz : Continuous fun q : ℝ × (Fin n → ℝ) × ℝ => fderiv ℝ G q (1, 0) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcGe : Continuous fun q : ℝ × (Fin n → ℝ) × ℝ => fderiv ℝ G q (0, 0, 1) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [hUz₂ s₀, (hasDerivAt_comp_snd_snd hGd s₀ x ε₀).deriv, hUz₁ ε₀,
    (hasDerivAt_comp_fst hGd s₀ x ε₀).deriv]
  rw [hUz₁ ε₀, (hasDerivAt_comp_fst hGd s₀ x ε₀).deriv] at hD
  change deriv (deriv W.P) s₀ - Gz s₀ ε₀ ≠ 0 at hD
  change HasDerivAt f (Ge s₀ ε₀ / (deriv (deriv W.P) s₀ - Gz s₀ ε₀)) ε₀
  -- the price function near the optimum
  have hs₀ : s₀ ∈ interior W.Z := W.supply_mem_interior hx hε₀E
  have hP1 : ContDiffOn ℝ 1 (deriv W.P) (interior W.Z) :=
    (W.contDiffOn_P.mono interior_subset).deriv_of_isOpen isOpen_interior (by norm_num)
  have hP2 : ContinuousOn (deriv (deriv W.P)) (interior W.Z) :=
    hP1.continuousOn_deriv_of_isOpen isOpen_interior le_rfl
  have hP1d : ∀ c ∈ interior W.Z, HasDerivAt (deriv W.P) (deriv (deriv W.P) c) c := fun c hc =>
    ((hP1.differentiableOn (by norm_num) c hc).differentiableAt
      (isOpen_interior.mem_nhds hc)).hasDerivAt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior s₀ hs₀
  -- the supply function is continuous at `ε₀`
  have hfc : ContinuousAt f ε₀ := by
    have h := (W.continuousOn_supply (x, ε₀) ⟨hx, hε₀E⟩).comp
      (continuous_const.prodMk continuous_id).continuousWithinAt
      (fun e (he : e ∈ W.E) => (⟨hx, he⟩ : (x, e) ∈ W.X ×ˢ W.E))
    exact h.continuousAt hE
  -- the first-order condition along `ε`
  have hfoc : ∀ e ∈ W.E, deriv W.P (f e) = G (f e, x, e) := fun e he => by
    have := W.deriv_sub_deriv_supply hx he
    rw [hUz] at this
    linarith
  -- the two mean value theorems
  have hkey : ∀ᶠ e in 𝓝[≠] ε₀, ∃ c ∈ uIcc s₀ (f e), ∃ d ∈ uIcc ε₀ e,
      (deriv (deriv W.P) c - Gz c e) * (f e - s₀) = Ge s₀ d * (e - ε₀) := by
    have h1 : ∀ᶠ e in 𝓝[≠] ε₀, e ∈ W.E ∧ f e ∈ Metric.ball s₀ r ∧ e ≠ ε₀ :=
      (Filter.Eventually.and (nhdsWithin_le_nhds hE) (Filter.Eventually.and
        (nhdsWithin_le_nhds (hfc (Metric.ball_mem_nhds s₀ hr))) self_mem_nhdsWithin))
    refine h1.mono fun e ⟨heE, hfe, hne⟩ => ?_
    have hfne : s₀ ≠ f e := fun h => hne ((W.strictMonoOn_supply hx).injOn heE hε₀E h.symm)
    have hseg : uIcc s₀ (f e) ⊆ interior W.Z :=
      ((convex_ball s₀ r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hfe).trans hball
    obtain ⟨c, hc, hceq⟩ := exists_mul_eq_sub_of_ne (f := fun z => deriv W.P z - G (z, x, e))
      (f' := fun z => deriv (deriv W.P) z - Gz z e) hfne
      (fun c hc => (hP1d c (hseg hc)).sub (hasDerivAt_comp_fst hGd c x e))
    obtain ⟨d, hd, hdeq⟩ := exists_mul_eq_sub_of_ne (f := fun e' => G (s₀, x, e'))
      (f' := fun e' => Ge s₀ e') (Ne.symm hne)
      (fun d _ => hasDerivAt_comp_snd_snd hGd s₀ x d)
    refine ⟨c, hc, d, hd, ?_⟩
    have h₁ := hfoc e heE
    have h₂ := hfoc ε₀ hε₀E
    rw [hceq, hdeq]
    rw [← hs₀def] at h₂
    linarith
  -- choose the intermediate points
  let ξ : ℝ → ℝ := fun e => Classical.epsilon fun c => c ∈ uIcc s₀ (f e) ∧ ∃ d ∈ uIcc ε₀ e,
      (deriv (deriv W.P) c - Gz c e) * (f e - s₀) = Ge s₀ d * (e - ε₀)
  let η : ℝ → ℝ := fun e => Classical.epsilon fun d => d ∈ uIcc ε₀ e ∧
      (deriv (deriv W.P) (ξ e) - Gz (ξ e) e) * (f e - s₀) = Ge s₀ d * (e - ε₀)
  have hξη : ∀ᶠ e in 𝓝[≠] ε₀, ξ e ∈ uIcc s₀ (f e) ∧ η e ∈ uIcc ε₀ e ∧
      (deriv (deriv W.P) (ξ e) - Gz (ξ e) e) * (f e - s₀) = Ge s₀ (η e) * (e - ε₀) :=
    hkey.mono fun e he => by
      have hξ := Classical.epsilon_spec he
      have hη := Classical.epsilon_spec hξ.2
      exact ⟨hξ.1, hη.1, hη.2⟩
  -- limits of the intermediate points
  have hfl : Tendsto f (𝓝[≠] ε₀) (𝓝 s₀) := hfc.tendsto.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun e : ℝ => e) (𝓝[≠] ε₀) (𝓝 ε₀) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hξl : Tendsto ξ (𝓝[≠] ε₀) (𝓝 s₀) := by
    have hd : Tendsto (fun e => |f e - s₀|) (𝓝[≠] ε₀) (𝓝 0) := by
      simpa using (hfl.sub_const s₀).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun e => s₀ - |f e - s₀|)
      (h := fun e => s₀ + |f e - s₀|) (by simpa using tendsto_const_nhds.sub hd)
      (by simpa using tendsto_const_nhds.add hd) ?_ ?_ <;>
    · refine hξη.mono fun e he => ?_
      have := abs_le.1 ((abs_sub_left_of_mem_uIcc he.1).trans le_rfl)
      linarith [this.1, this.2]
  have hηl : Tendsto η (𝓝[≠] ε₀) (𝓝 ε₀) := by
    have hd : Tendsto (fun e => |e - ε₀|) (𝓝[≠] ε₀) (𝓝 0) := by
      simpa using (hid.sub_const ε₀).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun e => ε₀ - |e - ε₀|)
      (h := fun e => ε₀ + |e - ε₀|) (by simpa using tendsto_const_nhds.sub hd)
      (by simpa using tendsto_const_nhds.add hd) ?_ ?_ <;>
    · refine hξη.mono fun e he => ?_
      have := abs_le.1 ((abs_sub_left_of_mem_uIcc he.2.1).trans le_rfl)
      linarith [this.1, this.2]
  -- limits of the two factors
  have hA : Tendsto (fun e => deriv (deriv W.P) (ξ e) - Gz (ξ e) e) (𝓝[≠] ε₀)
      (𝓝 (deriv (deriv W.P) s₀ - Gz s₀ ε₀)) := by
    refine ((hP2.continuousAt (isOpen_interior.mem_nhds hs₀)).tendsto.comp hξl).sub ?_
    exact (hcGz.tendsto (s₀, x, ε₀)).comp (hξl.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hid))
  have hB : Tendsto (fun e => Ge s₀ (η e)) (𝓝[≠] ε₀) (𝓝 (Ge s₀ ε₀)) :=
    (hcGe.tendsto (s₀, x, ε₀)).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds hηl))
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hB.div hA hD).congr' ?_
  filter_upwards [hξη, hA.eventually_ne hD, self_mem_nhdsWithin] with e he hAe hne
  rw [slope_def_field, ← hs₀def, Pi.div_apply, eq_div_iff (sub_ne_zero.2 hne),
    div_mul_eq_mul_div, div_eq_iff hAe]
  linarith [he.2.2]

-- Where the denominator is nonzero, it is negative and the derivative is positive.
theorem pos_deriv_supply {x : Fin n → ℝ} {ε₀ : ℝ} (hx : x ∈ W.X) (hε₀ : ε₀ ∈ interior W.E)
    (hD : deriv (deriv W.P) (W.supply x ε₀) -
      deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀) ≠ 0) :
    deriv (deriv W.P) (W.supply x ε₀) -
        deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀) < 0 ∧
      0 < deriv (fun e => deriv (fun z => W.U z x e) (W.supply x ε₀)) ε₀ /
        (deriv (deriv W.P) (W.supply x ε₀) -
          deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀)) := by
  have hderiv := hasDerivAt_iff_tendsto_slope.1 (W.hasDerivAt_supply hx hε₀ hD)
  have hE : W.E ∈ 𝓝 ε₀ := mem_interior_iff_mem_nhds.1 hε₀
  have hε₀E : ε₀ ∈ W.E := interior_subset hε₀
  have hnonneg : 0 ≤ deriv (fun e => deriv (fun z => W.U z x e) (W.supply x ε₀)) ε₀ /
      (deriv (deriv W.P) (W.supply x ε₀) -
        deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀)) := by
    refine ge_of_tendsto hderiv ?_
    filter_upwards [nhdsWithin_le_nhds hE, self_mem_nhdsWithin] with e he hne
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_nonneg_of_nonpos
        (sub_nonpos.2 ((W.strictMonoOn_supply hx he hε₀E h).le)) (sub_nonpos.2 h.le)
    · exact div_nonneg (sub_nonneg.2 ((W.strictMonoOn_supply hx hε₀E he h).le))
        (sub_nonneg.2 h.le)
  have hB := W.mixedDeriv_neg (W.supply x ε₀) x hx ε₀
  have hneg : deriv (deriv W.P) (W.supply x ε₀) -
      deriv (fun z => deriv (fun z' => W.U z' x ε₀) z) (W.supply x ε₀) < 0 := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact h
    · exact absurd hnonneg (not_le.2 (div_neg_of_neg_of_pos hB h))
  exact ⟨hneg, div_pos_of_neg_of_neg hB hneg⟩

theorem ae_mem_workerLaw : ∀ᵐ p ∂W.workerLaw, p ∈ W.X ×ˢ W.E := by
  have hX : MeasurableSet W.X := W.isCompact_X.isClosed.measurableSet
  have hE : MeasurableSet W.E := W.isCompact_E.isClosed.measurableSet
  have h1 : ((volume.restrict W.X).withDensity fun x => ENNReal.ofReal (W.fx x)) W.Xᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply hX.compl, compl_inter_self, measure_empty])
  have h2 : ((volume.restrict W.E).withDensity fun ε => ENNReal.ofReal (W.fε ε)) W.Eᶜ = 0 :=
    withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply hE.compl, compl_inter_self, measure_empty])
  rw [ae_iff]
  refine measure_mono_null (t := (W.Xᶜ ×ˢ univ) ∪ (univ ×ˢ W.Eᶜ)) ?_ (measure_union_null ?_ ?_)
  · intro p hp
    simp only [mem_ofPred_eq, mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, trivial⟩
    · exact Or.inr ⟨trivial, hp⟩
  · rw [workerLaw, Measure.prod_prod, h1, zero_mul]
  · rw [workerLaw, Measure.prod_prod, h2, mul_zero]

theorem aemeasurable_supply :
    AEMeasurable (fun p : (Fin n → ℝ) × ℝ => (W.supply p.1 p.2, p.1)) W.workerLaw := by
  have hS : MeasurableSet (W.X ×ˢ W.E) :=
    W.isCompact_X.isClosed.measurableSet.prod W.isCompact_E.isClosed.measurableSet
  have h := (W.continuousOn_supply.prodMk continuousOn_fst).aemeasurable hS (μ := W.workerLaw)
  rwa [Measure.restrict_eq_self_of_ae_mem W.ae_mem_workerLaw] at h

end WorkerModel

/-- **Worker side of a competitive hedonic equilibrium with nonadditive heterogeneity.** Jobs are
indexed by a scalar attribute $z$ in a compact set $\tilde Z \subseteq \mathbb{R}$, a disamenity
for workers, and $P$ is a twice continuously differentiable equilibrium wage (price) function on
$\tilde Z$. A worker with observed characteristics $x \in \tilde X \subseteq \mathbb{R}^n$ and a
scalar unobserved heterogeneity term $\varepsilon \in \tilde E \subseteq \mathbb{R}$, independent
of $x$, chooses $z \in \tilde Z$ to maximize the quasilinear utility $P(z) - U(z, x, \varepsilon)$.
The densities $f_x$ and $f_\varepsilon$ of $x$ and $\varepsilon$ are differentiable and strictly
positive on the compact sets $\tilde X$ and $\tilde E$; $U$ is twice continuously differentiable,
every worker has a unique optimum, which is interior to $\tilde Z$, and $U_{z\varepsilon} < 0$. The
*supply function* $z = s(x, \varepsilon)$ is the optimal choice. Then:

* $P_z(s(x, \varepsilon)) - U_z(s(x, \varepsilon), x, \varepsilon) = 0$, the first-order condition;
* $s$ is strictly increasing in $\varepsilon$ on $\tilde E$;
* $s$ is injective in $\varepsilon$ on $\tilde E$;
* at $\varepsilon$ interior to $\tilde E$ where the denominator
  $P_{zz}(s(x, \varepsilon)) - U_{zz}(s(x, \varepsilon), x, \varepsilon)$ is nonzero, it is
  negative, and $\partial s(x, \varepsilon) / \partial \varepsilon$ is
  $U_{z\varepsilon}(s(x, \varepsilon), x, \varepsilon)$ divided by it, which is positive.

The data of a single market are the price function $P$ and the joint distribution of
$(z, x) = (s(x, \varepsilon), x)$ among workers.

Here the value is the triple of the supply function, $P$ and the joint law of $(z, x)$, with the
properties above. Every worker of $\tilde X \times \tilde E$ participates; $P$ is a function on
$\mathbb{R}$, twice continuously differentiable on $\tilde Z$, and $U$ a twice continuously
differentiable function on $\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}$ with
$U_{z\varepsilon}(z, x, \varepsilon) < 0$ for every $z$, every $x \in \tilde X$ and every
$\varepsilon$; the supply function is $0$ off $\tilde X \times \tilde E$; and the law of
$(x, \varepsilon)$ is the product of the laws with densities $f_x$ on $\tilde X$ and
$f_\varepsilon$ on $\tilde E$. The densities enter only through that law: their
differentiability and positivity are assumed, as on the page, but not used. The derivative is
stated where the denominator is nonzero, as the implicit function theorem requires, since an
interior optimum makes the denominator only nonpositive.

Source's version: Heckman, Matzkin and Nesheim state the first-order condition (2.1) and, by the
implicit function theorem, the derivative (2.2), which they argue is positive because
$U_{z\varepsilon} < 0$ and the denominator is negative at an interior optimum (p. 1573), and they
deduce that $s$ is strictly monotone in $\varepsilon$; their workers may also stay out of the
market, for a reservation utility $V_0$ (p. 1572). The strict monotonicity is derived here from
the optimality of the choices and the first-order condition.

Source: J. J. Heckman, R. L. Matzkin and L. Nesheim, *Nonparametric identification and estimation
of nonadditive hedonic models*, Econometrica 78(5) (2010), 1569–1591, Section 2 (the worker's
problem, the maintained assumptions, (2.1), (2.2) and the monotonicity of $s$ in
$\varepsilon$). -/
noncomputable def workerSide (W : WorkerModel n) :
    {R : ((Fin n → ℝ) → ℝ → ℝ) × (ℝ → ℝ) × Measure (ℝ × (Fin n → ℝ)) //
      let s := R.1
      (∀ x ∈ W.X, ∀ ε ∈ W.E, s x ε ∈ interior W.Z ∧
        IsMaxOn (fun z => W.P z - W.U z x ε) W.Z (s x ε) ∧
        ∀ z ∈ W.Z, IsMaxOn (fun z => W.P z - W.U z x ε) W.Z z → z = s x ε) ∧
      (∀ x ∈ W.X, ∀ ε ∈ W.E, deriv W.P (s x ε) - deriv (fun z => W.U z x ε) (s x ε) = 0) ∧
      (∀ x ∈ W.X, StrictMonoOn (s x) W.E) ∧
      (∀ x ∈ W.X, InjOn (s x) W.E) ∧
      (∀ x ∈ W.X, ∀ ε ∈ interior W.E,
        deriv (deriv W.P) (s x ε) - deriv (fun z => deriv (fun z' => W.U z' x ε) z) (s x ε) ≠ 0 →
          deriv (deriv W.P) (s x ε) -
              deriv (fun z => deriv (fun z' => W.U z' x ε) z) (s x ε) < 0 ∧
            HasDerivAt (s x) (deriv (fun e => deriv (fun z => W.U z x e) (s x ε)) ε /
              (deriv (deriv W.P) (s x ε) -
                deriv (fun z => deriv (fun z' => W.U z' x ε) z) (s x ε))) ε ∧
            0 < deriv (fun e => deriv (fun z => W.U z x e) (s x ε)) ε /
              (deriv (deriv W.P) (s x ε) -
                deriv (fun z => deriv (fun z' => W.U z' x ε) z) (s x ε))) ∧
      R.2.1 = W.P ∧
      AEMeasurable (fun p : (Fin n → ℝ) × ℝ => (s p.1 p.2, p.1)) W.workerLaw ∧
      R.2.2 = W.workerLaw.map fun p => (s p.1 p.2, p.1)} :=
  ⟨(W.supply, W.P, W.workerLaw.map fun p => (W.supply p.1 p.2, p.1)),
    fun _ hx _ hε => ⟨W.supply_mem_interior hx hε, (W.supply_spec hx hε).2,
      fun _ hz hmax => W.eq_supply hx hε hz hmax⟩,
    fun _ hx _ hε => W.deriv_sub_deriv_supply hx hε,
    fun _ hx => W.strictMonoOn_supply hx,
    fun _ hx => (W.strictMonoOn_supply hx).injOn,
    fun _ hx _ hε hD => ⟨(W.pos_deriv_supply hx hε hD).1, W.hasDerivAt_supply hx hε hD,
      (W.pos_deriv_supply hx hε hD).2⟩,
    rfl, W.aemeasurable_supply, rfl⟩

end Domains.Economics.NonadditiveHedonic
