/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.GlobalDeterminantCriterion.Coordinates
public import Domains.Biology.GlobalDeterminantCriterion.Dissipation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.LinearAlgebra.Determinant

/-!
# Euclidean coordinates on a class

For a row-reduced conservation matrix `W` with pivots `piv`, a point of the affine space
`W x = c` is determined by its non-pivot coordinates. This file identifies these coordinates
with the Euclidean space `ℝˢ`, `s` the number of non-pivot coordinates, and transports the class
`P_c`, the vector field and the flow to `ℝˢ`.

## References

* C. Conradi, E. Feliu, M. Mincheva and C. Wiuf, "Identifying parameter regions for
  multistationarity", PLoS Computational Biology 13 (2017) e1005751, arXiv:1608.03993,
  Supporting Information, around Eq. (21), where the class is parametrized by the non-pivot
  coordinates.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted

variable {n ℓ d : ℕ} {G : ReactionSystem n ℓ} {W : Matrix (Fin d) (Fin n) ℝ}
  {piv : Fin d → Fin n} {c : Fin d → ℝ}

/-- The dimension of a class: the number of non-pivot coordinates. -/
abbrev classDim (piv : Fin d → Fin n) : ℕ := Fintype.card (NonPivot piv)

/-- The Euclidean space of non-pivot coordinates. -/
abbrev ClassSpace (piv : Fin d → Fin n) : Type := EuclideanSpace ℝ (Fin (classDim piv))

/-- Euclidean coordinates on the non-pivot coordinates. -/
def eucl (piv : Fin d → Fin n) : ClassSpace piv ≃L[ℝ] (NonPivot piv → ℝ) :=
  (EuclideanSpace.equiv (Fin (classDim piv)) ℝ).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : NonPivot piv => ℝ)
      (Fintype.equivFin (NonPivot piv)).symm)

/-- The point of the class with Euclidean coordinates `v`. -/
def xOf (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) (c : Fin d → ℝ)
    (v : ClassSpace piv) : Fin n → ℝ :=
  classPoint W piv c (eucl piv v)

/-- The Euclidean coordinates of a point. -/
def vOf (piv : Fin d → Fin n) (x : Fin n → ℝ) : ClassSpace piv :=
  (eucl piv).symm (restrictNonPivot piv x)

theorem restrictNonPivot_classPoint (y : NonPivot piv → ℝ) :
    restrictNonPivot piv (classPoint W piv c y) = y := by
  funext j
  exact classPoint_nonPivot c y j

theorem vOf_xOf (v : ClassSpace piv) : vOf piv (xOf W piv c v) = v := by
  rw [vOf, xOf, restrictNonPivot_classPoint, ContinuousLinearEquiv.symm_apply_apply]

theorem xOf_vOf {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    {x : Fin n → ℝ} (hx : W.mulVec x = c) : xOf W piv c (vOf piv x) = x := by
  rw [xOf, vOf, ContinuousLinearEquiv.apply_symm_apply]
  exact classPoint_eq hW hx

theorem continuous_xOf : Continuous (xOf W piv c) := by
  unfold xOf classPoint
  fun_prop

theorem continuous_vOf : Continuous (vOf (d := d) (n := n) piv) := by
  unfold vOf
  fun_prop

theorem xOf_add_smul (v w : ClassSpace piv) (a : ℝ) :
    xOf W piv c (v + a • w) = xOf W piv c v + a • ((classMat W piv).mulVec (eucl piv w)) := by
  simp only [xOf, classPoint, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

/-- The class `P_c` in Euclidean coordinates. -/
def PV (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) (c : Fin d → ℝ) :
    Set (ClassSpace piv) :=
  {v | ∀ i, 0 ≤ xOf W piv c v i}

/-- The positive class `P_c^+` in Euclidean coordinates. -/
def UV (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n) (c : Fin d → ℝ) :
    Set (ClassSpace piv) :=
  {v | ∀ i, 0 < xOf W piv c v i}

theorem isClosed_PV : IsClosed (PV W piv c) := by
  simp only [PV, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    ((continuous_apply i).comp continuous_xOf)

theorem isOpen_UV : IsOpen (UV W piv c) := by
  simp only [UV, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_xOf)

theorem UV_subset_PV : UV W piv c ⊆ PV W piv c := fun _ hv i => (hv i).le

theorem xOf_lineMap (v w : ClassSpace piv) (t : ℝ) :
    xOf W piv c ((1 - t) • v + t • w) = (1 - t) • xOf W piv c v + t • xOf W piv c w := by
  ext i
  simp only [xOf, classPoint, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul]
  ring

theorem convex_PV : Convex ℝ (PV W piv c) := by
  intro v hv w hw a b ha hb hab i
  have hb' : a = 1 - b := by linarith
  subst hb'
  rw [xOf_lineMap]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))

theorem convex_UV : Convex ℝ (UV W piv c) := by
  intro v hv w hw a b ha hb hab i
  have hb' : a = 1 - b := by linarith
  subst hb'
  rw [xOf_lineMap]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h, zero_mul, zero_add]
    have : b = 1 := by linarith
    rw [this, one_mul]; exact hw i
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hv i)) (mul_nonneg hb (hw i).le)

theorem mem_classSet_xOf {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    {v : ClassSpace piv} (hv : v ∈ PV W piv c) : xOf W piv c v ∈ classSet W c :=
  ⟨hv, mulVec_classPoint hW c _⟩

theorem mem_posClassSet_xOf {N : Matrix (Fin n) (Fin ℓ) ℝ}
    (hW : IsRowReducedConservation N W piv) {v : ClassSpace piv} (hv : v ∈ UV W piv c) :
    xOf W piv c v ∈ posClassSet W c :=
  ⟨hv, mulVec_classPoint hW c _⟩

theorem vOf_mem_PV {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    {x : Fin n → ℝ} (hx : x ∈ classSet W c) : vOf piv x ∈ PV W piv c := by
  intro i; rw [xOf_vOf hW hx.2]; exact hx.1 i

theorem vOf_mem_UV {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    {x : Fin n → ℝ} (hx : x ∈ posClassSet W c) : vOf piv x ∈ UV W piv c := by
  intro i; rw [xOf_vOf hW hx.2]; exact hx.1 i

/-- A vector annihilated by `W` whose non-pivot coordinates vanish is zero. -/
theorem eq_zero_of_restrict_eq_zero {N : Matrix (Fin n) (Fin ℓ) ℝ}
    (hW : IsRowReducedConservation N W piv) {u : Fin n → ℝ} (hWu : W.mulVec u = 0)
    (hu : restrictNonPivot piv u = 0) : u = 0 := by
  have h := classPoint_eq (c := 0) hW hWu
  have h0 : (fun j : NonPivot piv => u j) = 0 := hu
  rw [h0] at h
  rw [← h]
  ext i
  simp only [classPoint, Matrix.mulVec_zero, add_zero, classBase, Pi.zero_apply]
  split_ifs <;> rfl

/-- The vector field in Euclidean coordinates. -/
def FV (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (c : Fin d → ℝ) (v : ClassSpace piv) : ClassSpace piv :=
  vOf piv (G.f (xOf W piv c v))

theorem FV_eq_zero_iff {N : Matrix (Fin n) (Fin ℓ) ℝ} (hW : IsRowReducedConservation N W piv)
    (hWN : W * G.N = 0) (v : ClassSpace piv) : FV G W piv c v = 0 ↔ G.f (xOf W piv c v) = 0 := by
  constructor
  · intro h
    have h1 : restrictNonPivot piv (G.f (xOf W piv c v)) = 0 := by
      have := congrArg (eucl piv) h
      simpa [FV, vOf] using this
    exact eq_zero_of_restrict_eq_zero hW (mulVec_f_eq_zero hWN _) h1
  · intro h
    simp [FV, h, vOf]

theorem contDiff_FV (hG : G.Admissible) : ContDiff ℝ 1 (FV G W piv c) := by
  have hf := ReactionSystem.contDiff_f hG
  have hx : ContDiff ℝ 1 (xOf W piv c) := by
    unfold xOf classPoint
    exact contDiff_const.add ((classLin W piv).contDiff.comp (eucl piv).contDiff)
  unfold FV vOf
  exact ((eucl piv).symm.contDiff.comp (restrictNonPivot piv).contDiff).comp (hf.comp hx)

/-! ### The flow in Euclidean coordinates -/

/-- **The flow is differentiable at time `0`, uniformly on compact sets.** -/
theorem ReactionSystem.flow_sub_le (hG : G.Admissible)
    (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y) {C : Set (Fin n → ℝ)}
    (hC : IsCompact C) (hCc : C ⊆ classSet W c) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀, ∀ x ∈ C, ‖G.flow τ x - x - τ • G.f x‖ ≤ ε * τ := by
  set D := (fun p : ℝ × (Fin n → ℝ) => G.flow p.1 p.2) '' (Icc 0 1 ×ˢ C) with hD
  have hDc : IsCompact D := (isCompact_Icc.prod hC).image_of_continuousOn
    ((G.continuousOn_flow hG hex).mono fun p hp => ⟨hp.1.1, hCc hp.2⟩)
  have hfc : Continuous G.f := (ReactionSystem.contDiff_f hG).continuous
  obtain ⟨M₀, hM₀⟩ := hDc.exists_bound_of_continuousOn hfc.continuousOn
  set M := max M₀ 0
  have hM : ∀ y ∈ D, ‖G.f y‖ ≤ M := fun y hy => (hM₀ y hy).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hDc.uniformContinuousOn_of_continuous hfc.continuousOn) ε hε
  have hmemD : ∀ x ∈ C, ∀ u ∈ Icc (0 : ℝ) 1, G.flow u x ∈ D := fun x hx u hu =>
    ⟨(u, x), ⟨hu, hx⟩, rfl⟩
  refine ⟨min 1 (δ / (M + 1)), by positivity, fun τ hτ x hx => ?_⟩
  have hτ1 : τ ≤ 1 := hτ.2.trans (min_le_left _ _)
  have hτδ : M * τ < δ := by
    have h1 : τ ≤ δ / (M + 1) := hτ.2.trans (min_le_right _ _)
    have h2 : M * τ ≤ M * (δ / (M + 1)) := mul_le_mul_of_nonneg_left h1 hM0
    have h3 : M * (δ / (M + 1)) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hy := G.isTrajectory_flow (hex x (hCc hx))
  have hx0 : G.flow 0 x = x := G.flow_zero (hex x (hCc hx))
  -- the flow moves at speed at most `M`
  have hmove : ∀ u ∈ Icc (0 : ℝ) τ, ‖G.flow u x - x‖ ≤ M * u := by
    intro u hu
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => G.flow u x)
      (f' := fun u => G.f (G.flow u x)) (C := M) (a := 0) (b := τ)
      (fun v hv => (hy.2 v hv.1).hasDerivWithinAt)
      (fun v hv => hM _ (hmemD x hx v ⟨hv.1, hv.2.le.trans hτ1⟩)) u hu
    simpa [hx0] using this
  -- the derivative stays within `ε` of `f x`
  have hderiv : ∀ u ∈ Ico (0 : ℝ) τ, ‖G.f (G.flow u x) - G.f x‖ ≤ ε := by
    intro u hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le.trans hτ1⟩
    have h1 : dist (G.flow u x) x < δ := by
      rw [dist_eq_norm]
      calc ‖G.flow u x - x‖ ≤ M * u := hmove u ⟨hu.1, hu.2.le⟩
        _ ≤ M * τ := mul_le_mul_of_nonneg_left hu.2.le hM0
        _ < δ := hτδ
    have h2 := hunif _ (hmemD x hx u hu') x (by
      simpa [hx0] using hmemD x hx 0 ⟨le_rfl, zero_le_one⟩) h1
    rw [dist_eq_norm] at h2
    exact h2.le
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u => G.flow u x - u • G.f x) (f' := fun u => G.f (G.flow u x) - G.f x)
    (C := ε) (a := 0) (b := τ)
    (fun v hv => by
      have h := (hy.2 v hv.1).sub ((hasDerivAt_id v).smul_const (G.f x))
      rw [one_smul] at h
      exact h.hasDerivWithinAt)
    hderiv τ ⟨hτ.1.le, le_rfl⟩
  simp only [hx0, zero_smul, sub_zero] at this
  rwa [sub_right_comm] at this

/-- The flow in Euclidean coordinates. -/
def flowV (G : ReactionSystem n ℓ) (W : Matrix (Fin d) (Fin n) ℝ) (piv : Fin d → Fin n)
    (c : Fin d → ℝ) (t : ℝ) (v : ClassSpace piv) : ClassSpace piv :=
  vOf piv (G.flow t (xOf W piv c v))

section FlowV

variable (hG : G.Admissible) (hW : IsRowReducedConservation G.N W piv)
  (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y)
include hG hW hex

theorem xOf_flowV {v : ClassSpace piv} (hv : v ∈ PV W piv c) {t : ℝ} (ht : 0 ≤ t) :
    xOf W piv c (flowV G W piv c t v) = G.flow t (xOf W piv c v) :=
  xOf_vOf hW (G.flow_mem_classSet hG hW.2.1 hex (mem_classSet_xOf hW hv) ht).2

theorem flowV_mem_PV {v : ClassSpace piv} (hv : v ∈ PV W piv c) {t : ℝ} (ht : 0 ≤ t) :
    flowV G W piv c t v ∈ PV W piv c := by
  intro i
  rw [xOf_flowV hG hW hex hv ht]
  exact (G.flow_mem_classSet hG hW.2.1 hex (mem_classSet_xOf hW hv) ht).1 i

omit hG in
theorem flowV_zero {v : ClassSpace piv} (hv : v ∈ PV W piv c) : flowV G W piv c 0 v = v := by
  rw [flowV, G.flow_zero (hex _ (mem_classSet_xOf hW hv)), vOf_xOf]

theorem continuousOn_flowV :
    ContinuousOn (fun p : ℝ × ClassSpace piv => flowV G W piv c p.1 p.2)
      (Ici 0 ×ˢ PV W piv c) := by
  have h := (G.continuousOn_flow hG hex).comp
    (continuous_fst.prodMk (continuous_xOf.comp continuous_snd)).continuousOn
    (fun p (hp : p ∈ Ici 0 ×ˢ PV W piv c) => ⟨hp.1, mem_classSet_xOf hW hp.2⟩)
  exact continuous_vOf.comp_continuousOn h

omit hG in
theorem hasDerivAt_flowV {v : ClassSpace piv} (hv : v ∈ PV W piv c) :
    HasDerivAt (fun t => flowV G W piv c t v) (FV G W piv c v) 0 := by
  have hy := G.isTrajectory_flow (hex _ (mem_classSet_xOf hW hv))
  have h := ((eucl piv).symm.toContinuousLinearMap.comp
    (restrictNonPivot piv)).hasFDerivAt.comp_hasDerivAt 0 (hy.2 0 le_rfl)
  simp only [hy.1] at h
  exact h

/-- **The vector field points into the class.** If `ν` is an outward normal of `P_c` at `q`,
that is `⟪ν, w - q⟫ ≤ 0` for every `w ∈ P_c`, then `⟪ν, F q⟫ ≤ 0`.

Source: derived here, from the forward invariance of `P_c`. -/
theorem inner_FV_nonpos {q : ClassSpace piv} (hq : q ∈ PV W piv c) {ν : ClassSpace piv}
    (hν : ∀ w ∈ PV W piv c, inner ℝ ν (w - q) ≤ 0) : inner ℝ ν (FV G W piv c q) ≤ 0 := by
  have hφ : HasDerivAt (fun t => inner ℝ ν (flowV G W piv c t q - q))
      (inner ℝ ν (FV G W piv c q)) 0 := by
    have := ((innerSL ℝ ν).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_flowV hW hex hq).sub_const q))
    exact this
  have hslope := hasDerivAt_iff_tendsto_slope.1 hφ
  have hle : ∀ᶠ t in 𝓝[≠] (0 : ℝ) ⊓ 𝓟 (Ioi 0),
      slope (fun t => inner ℝ ν (flowV G W piv c t q - q)) 0 t ≤ 0 := by
    refine (eventually_principal.2 fun t ht => ?_).filter_mono inf_le_right
    rw [slope_def_field, flowV_zero hW hex hq, sub_self, inner_zero_right, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hν _ (flowV_mem_PV hG hW hex hq (mem_Ioi.1 ht).le))
      (by rw [sub_zero]; exact (mem_Ioi.1 ht).le)
  have hne : (𝓝[≠] (0 : ℝ) ⊓ 𝓟 (Ioi 0)).NeBot := by
    rw [← nhdsWithin_inter', show ({0}ᶜ ∩ Ioi (0 : ℝ)) = Ioi 0 by
      ext t; simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_Ioi]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.ne', h⟩]
    infer_instance
  exact le_of_tendsto (hslope.mono_left inf_le_left) hle

end FlowV

/-- `vOf` as a continuous linear map. -/
def vOfL (piv : Fin d → Fin n) : (Fin n → ℝ) →L[ℝ] ClassSpace piv :=
  (eucl piv).symm.toContinuousLinearMap.comp (restrictNonPivot piv)

theorem vOfL_apply (x : Fin n → ℝ) : vOfL piv x = vOf piv x := rfl

section FlowV2

variable (hG : G.Admissible) (hW : IsRowReducedConservation G.N W piv)
  (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y)
include hG hW hex

/-- **The flow is differentiable at time `0`, uniformly on compact subsets of the class**, in
Euclidean coordinates. -/
theorem flowV_sub_le {C : Set (ClassSpace piv)} (hC : IsCompact C) (hCP : C ⊆ PV W piv c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀, ∀ q ∈ C,
      ‖flowV G W piv c τ q - q - τ • FV G W piv c q‖ ≤ ε * τ := by
  set L := vOfL piv
  obtain ⟨τ₀, hτ₀, h⟩ := G.flow_sub_le hG hex (hC.image continuous_xOf)
    (by rintro _ ⟨q, hq, rfl⟩; exact mem_classSet_xOf hW (hCP hq)) (ε := ε / (‖L‖ + 1))
    (by positivity)
  refine ⟨τ₀, hτ₀, fun τ hτ q hq => ?_⟩
  have hx := h τ hτ (xOf W piv c q) ⟨q, hq, rfl⟩
  have heq : flowV G W piv c τ q - q - τ • FV G W piv c q =
      L (G.flow τ (xOf W piv c q) - xOf W piv c q - τ • G.f (xOf W piv c q)) := by
    rw [map_sub, map_sub, map_smul]
    simp only [L, vOfL_apply, flowV, FV, vOf_xOf]
  rw [heq]
  calc ‖L (G.flow τ (xOf W piv c q) - xOf W piv c q - τ • G.f (xOf W piv c q))‖
      ≤ ‖L‖ * ‖G.flow τ (xOf W piv c q) - xOf W piv c q - τ • G.f (xOf W piv c q)‖ :=
        L.le_opNorm _
    _ ≤ ‖L‖ * (ε / (‖L‖ + 1) * τ) := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ ≤ ε * τ := by
        have hτ0 : 0 ≤ τ := hτ.1.le
        have : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg L]
        nlinarith

end FlowV2

section Dissip

variable (hG : G.Admissible) (hW : IsRowReducedConservation G.N W piv)
  (hex : ∀ x ∈ classSet W c, ∃ y, G.IsTrajectory x y)
  {K : Set (Fin n → ℝ)} (habs : ∀ x ∈ classSet W c, ∀ᶠ t in atTop, G.flow t x ∈ K)
include hG hW hex habs

/-- **Periodic points lie in the absorbing set**, in Euclidean coordinates. -/
theorem mem_image_of_flowV_eq_self {v : ClassSpace piv} (hv : v ∈ PV W piv c) {τ : ℝ}
    (hτ : 0 < τ) (hfix : flowV G W piv c τ v = v) : v ∈ vOf piv '' K := by
  have h1 : G.flow τ (xOf W piv c v) = xOf W piv c v := by
    rw [← xOf_flowV hG hW hex hv hτ.le, hfix]
  exact ⟨_, G.mem_of_flow_eq_self hG hex habs (mem_classSet_xOf hW hv) hτ h1, vOf_xOf v⟩

/-- **Equilibria lie in the absorbing set**, in Euclidean coordinates. -/
theorem mem_image_of_FV_eq_zero {v : ClassSpace piv} (hv : v ∈ PV W piv c)
    (hF : FV G W piv c v = 0) : v ∈ vOf piv '' K := by
  have h1 : G.f (xOf W piv c v) = 0 := (FV_eq_zero_iff hW hW.2.1 v).1 hF
  exact ⟨_, G.mem_of_f_eq_zero hG hex habs (mem_classSet_xOf hW hv) h1, vOf_xOf v⟩

include hG hW hex habs in
/-- **A compact set absorbing compact sets**, in Euclidean coordinates. -/
theorem exists_absorbingV (hK : IsCompact K) (hKc : K ⊆ classSet W c) :
    ∃ A : Set (ClassSpace piv), IsCompact A ∧ A ⊆ PV W piv c ∧ vOf piv '' K ⊆ A ∧
      ∀ C, IsCompact C → C ⊆ PV W piv c →
        ∃ T, ∀ t, T ≤ t → ∀ v ∈ C, flowV G W piv c t v ∈ A := by
  obtain ⟨A, hA, hAc, hKA, habsA⟩ := G.exists_absorbing hG hex hK hKc habs hW.2.1
  refine ⟨vOf piv '' A, hA.image continuous_vOf, ?_, image_mono hKA, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact vOf_mem_PV hW (hAc hx)
  · intro C hC hCP
    obtain ⟨T, hT⟩ := habsA (xOf W piv c '' C) (hC.image continuous_xOf)
      (by rintro _ ⟨v, hv, rfl⟩; exact mem_classSet_xOf hW (hCP hv))
    exact ⟨T, fun t ht v hv => ⟨_, hT t ht _ ⟨v, hv, rfl⟩, rfl⟩⟩

end Dissip

/-- **The derivative of the vector field is injective on the positive class** when `det M ≠ 0`. -/
theorem injective_fderiv_FV (hG : G.Admissible) (hW : IsRowReducedConservation G.N W piv)
    {v : ClassSpace piv} (hdet : (G.M W piv (xOf W piv c v)).det ≠ 0) :
    Function.Injective (fderiv ℝ (FV G W piv c) v) := by
  classical
  have hf : DifferentiableAt ℝ G.f (classPoint W piv c (eucl piv v)) :=
    (ReactionSystem.contDiff_f hG).differentiable one_ne_zero _
  set D := (restrictNonPivot piv).comp ((fderiv ℝ G.f (classPoint W piv c (eucl piv v))).comp
    (classLin W piv)) with hD
  have hFV : HasFDerivAt (FV G W piv c)
      ((eucl piv).symm.toContinuousLinearMap.comp (D.comp (eucl piv).toContinuousLinearMap)) v := by
    have h1 := hasFDerivAt_classField (G := G) (c := c) hf
    have h2 := (eucl piv).symm.hasFDerivAt.comp v (h1.comp v (eucl piv).hasFDerivAt)
    convert h2 using 1
    funext w
    rfl
  rw [hFV.fderiv]
  have hmat : LinearMap.toMatrix' (D : (NonPivot piv → ℝ) →ₗ[ℝ] NonPivot piv → ℝ) =
      classJac G W piv c (eucl piv v) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, classJac, (hasFDerivAt_classField hf).fderiv]
    rfl
  have hdetD : LinearMap.det (D : (NonPivot piv → ℝ) →ₗ[ℝ] NonPivot piv → ℝ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix', hmat, ← det_M_classPoint hW hf]
    exact hdet
  have hDinj : Function.Injective D := by
    have hu : IsUnit (D : (NonPivot piv → ℝ) →ₗ[ℝ] NonPivot piv → ℝ) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdetD)
    exact (Module.End.isUnit_iff _).1 hu |>.injective
  intro a b hab
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply] at hab
  exact (eucl piv).injective (hDinj ((eucl piv).symm.injective hab))

end WantedExt.Biology.Biophysics.MultistationarityDegreeCriterionWanted
