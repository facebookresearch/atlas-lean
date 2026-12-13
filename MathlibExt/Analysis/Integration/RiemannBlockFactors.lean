/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.BoxRiemannFubini
public import MathlibExt.Analysis.Integration.BoxRiemannLebesgueCriterion
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Separated factors in tagged Riemann integrals

Adding dummy coordinates neither creates nor destroys tagged Riemann integrability. Two
integrable functions in disjoint coordinate blocks have an integrable product, with integral
the product of their integrals. No hypotheses are made outside the closed boxes.
-/

public section

open Set Filter MeasureTheory BoxIntegral Function
open scoped Topology

namespace RiemannBlockFactors

local notation "RI" => BoxIntegral.IntegrationParams.Riemann
local notation "V" => BoxIntegral.BoxAdditiveMap.volume
variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
private theorem block_mem (R : Box ι) (S : Box κ) (z : ι ⊕ κ → ℝ) :
    z ∈ Box.Icc (R.blockProd S) ↔ z ∘ Sum.inl ∈ Box.Icc R ∧ z ∘ Sum.inr ∈ Box.Icc S := by
  constructor
  · intro h; exact ⟨⟨fun i => h.1 (.inl i), fun i => h.2 (.inl i)⟩,
      ⟨fun j => h.1 (.inr j), fun j => h.2 (.inr j)⟩⟩
  · rintro ⟨hx, hy⟩; constructor <;> rintro (i | j)
    · exact hx.1 i
    · exact hy.1 j
    · exact hx.2 i
    · exact hy.2 j

private theorem volume_blocks (A : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    volume {z : ι ⊕ κ → ℝ | z ∘ Sum.inl ∈ A ∧ z ∘ Sum.inr ∈ B} = volume A * volume B := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  change volume (e ⁻¹' (A ×ˢ B)) = _
  rw [(volume_measurePreserving_sumPiEquivProdPi _).measure_preimage_emb e.measurableEmbedding,
    Measure.volume_eq_prod, Measure.prod_prod]

omit [Fintype ι] [Fintype κ] in
private theorem left_cont_iff (R : Box ι) (S : Box κ) (f : (ι → ℝ) → ℝ) {z : ι ⊕ κ → ℝ}
    (hz : z ∈ Box.Icc (R.blockProd S)) :
    ContinuousWithinAt (fun u => f (u ∘ Sum.inl)) (Box.Icc (R.blockProd S)) z ↔
      ContinuousWithinAt f (Box.Icc R) (z ∘ Sum.inl) := by
  constructor
  · intro h; let j := fun x : ι → ℝ => Sum.elim x (z ∘ Sum.inr)
    have hj : Continuous j := continuous_pi fun i => by
      cases i with
      | inl i => exact continuous_apply i
      | inr i => exact continuous_const
    have hid : j (z ∘ Sum.inl) = z := funext fun i => by cases i <;> rfl
    rw [← hid] at h
    exact h.comp hj.continuousWithinAt (fun x hx => (block_mem R S _).mpr
      ⟨hx, ((block_mem R S z).mp hz).2⟩)
  · intro h
    exact h.comp (f := fun u : ι ⊕ κ → ℝ => u ∘ Sum.inl)
      (continuous_pi fun i => continuous_apply (Sum.inl i)).continuousWithinAt
      (fun u hu => ((block_mem R S u).mp hu).1)

/-- **A function is Riemann integrable exactly when its lift to a product box is.**
Let $R$ and $S$ be boxes in finite real coordinate spaces, every side of positive length.
For a real function $f$ on the first coordinate space, $(x,y)\mapsto f(x)$ is tagged Riemann
integrable on $R\times S$ if and only if $f$ is tagged Riemann integrable on $R$. Tags lie in
the closed cells, and volume gives the cell weights. No boundedness assumption is needed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.7, p. 107, asks for the forward lift from an interval to a rectangle and its integral.
The converse and the finite coordinate blocks are derived here. -/
theorem lift_iff (R : Box ι) (S : Box κ) (f : (ι → ℝ) → ℝ) :
    BoxIntegral.Integrable (R.blockProd S) RI (fun z => f (z ∘ Sum.inl)) V ↔
      BoxIntegral.Integrable R RI f V := by
  let bad := {x ∈ Box.Icc R | ¬ContinuousWithinAt f (Box.Icc R) x}
  have he : {z ∈ Box.Icc (R.blockProd S) | ¬ContinuousWithinAt (fun u => f (u ∘ Sum.inl))
      (Box.Icc (R.blockProd S)) z} =
      {z : ι ⊕ κ → ℝ | z ∘ Sum.inl ∈ bad ∧ z ∘ Sum.inr ∈ Box.Icc S} := by
    ext z; by_cases hz : z ∈ Box.Icc (R.blockProd S)
    · obtain ⟨hx, hy⟩ := (block_mem R S z).mp hz; simp [hz, hx, hy, bad, left_cont_iff R S f hz]
    · have H := (block_mem R S z).not.mp hz; simp [hz, bad]; tauto
  have hvol : volume (Box.Icc S) ≠ 0 := by
    rw [Box.Icc_def, Real.volume_Icc_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ENNReal.ofReal_ne_zero_iff.mpr
      (sub_pos.mpr (S.lower_lt_upper i))
  constructor
  · intro hf; obtain ⟨C, hc⟩ := exists_forall_abs_le_of_integrable_riemann hf
    apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero ⟨C, ?_⟩).mpr
    · have hn := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf
      rw [he, volume_blocks, mul_eq_zero] at hn; exact hn.resolve_right hvol
    · intro x hx; exact hc (Sum.elim x S.upper) ((block_mem R S _).mpr ⟨hx, S.upper_mem_Icc⟩)
  · intro hf; obtain ⟨C, hc⟩ := exists_forall_abs_le_of_integrable_riemann hf
    apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
      ⟨C, fun z hz => hc _ ((block_mem R S z).mp hz).1⟩).mpr
    have hn : volume bad = 0 := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf
    rw [he, volume_blocks, hn, zero_mul]

private theorem right_lift (R : Box ι) (S : Box κ) {g : (κ → ℝ) → ℝ}
    (hg : BoxIntegral.Integrable S RI g V) :
    BoxIntegral.Integrable (R.blockProd S) RI (fun z => g (z ∘ Sum.inr)) V := by
  obtain ⟨C, hc⟩ := exists_forall_abs_le_of_integrable_riemann hg
  apply (integrable_riemann_iff_volume_setOf_not_continuousWithinAt_eq_zero
    ⟨C, fun z hz => hc _ ((block_mem R S z).mp hz).2⟩).mpr
  let bad := {y ∈ Box.Icc S | ¬ContinuousWithinAt g (Box.Icc S) y}
  have hn : volume bad = 0 := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hg
  apply measure_mono_null (t := {z : ι ⊕ κ → ℝ | z ∘ Sum.inl ∈ Box.Icc R ∧ z ∘ Sum.inr ∈ bad}) _
    (by rw [volume_blocks, hn, mul_zero])
  rintro z ⟨hz, hh⟩; obtain ⟨hx, hy⟩ := (block_mem R S z).mp hz
  refine ⟨hx, hy, fun h => hh ?_⟩
  exact h.comp (f := fun u : ι ⊕ κ → ℝ => u ∘ Sum.inr)
    (continuous_pi fun i => continuous_apply (Sum.inr i)).continuousWithinAt
    (fun u hu => ((block_mem R S u).mp hu).2)

private theorem agrees {R : Box ι} {f : (ι → ℝ) → ℝ} (hf : BoxIntegral.Integrable R RI f V) :
    BoxIntegral.integral R RI f V = ∫ x in R, f x := by
  let C := {x | ContinuousAt f x}
  have hC : (R : Set _) ≤ᵐ[volume] C := by
    have ho : Box.Ioo R =ᵐ[volume] Box.Icc R := Measure.univ_pi_Ioo_ae_eq_Icc
    have hn := volume_setOf_not_continuousWithinAt_eq_zero_of_integrable_riemann hf
    have hae : ∀ᵐ x ∂volume, x ∈ Box.Icc R → ContinuousWithinAt f (Box.Icc R) x := by
      simpa only [ae_iff, Classical.not_imp] using hn
    filter_upwards [ho, hae] with x hx hcont hR
    have hcc := Box.coe_subset_Icc hR
    have hin : x ∈ Box.Ioo R := hx.mpr hcc
    have hopen : IsOpen (Box.Ioo R) := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    exact (hcont hcc).continuousAt (mem_of_superset (hopen.mem_nhds hin) R.Ioo_subset_Icc)
  obtain ⟨B, hb⟩ := exists_forall_abs_le_of_integrable_riemann hf
  have hc : ContinuousOn f C := fun _ h => h.continuousWithinAt
  have hmeas := (hc.aestronglyMeasurable (measurableSet_of_continuousAt f) (μ := volume))
    |>.mono_measure (Measure.restrict_mono_ae hC)
  have hi : IntegrableOn f R := (integrableOn_const (C := B) (R.measure_coe_lt_top volume).ne).mono'
    hmeas ((ae_restrict_mem R.measurableSet_coe).mono fun x hx =>
      (Real.norm_eq_abs _).trans_le (hb x (Box.coe_subset_Icc hx)))
  exact (hf.hasIntegral.mono bot_le).unique (hi.hasBoxIntegral ⊥ rfl)

/-- **Tagged Riemann integrals factor for a product in separate coordinate blocks.**
Let $R$ and $S$ be boxes in finite real coordinate spaces, every side of positive length.
If the real functions $f$ and $g$ have tagged Riemann integrals $a$ on $R$ and $b$ on $S$,
then $(x,y)\mapsto f(x)g(y)$ has tagged Riemann integral $ab$ on $R\times S$. All tags may
lie on the boundaries of their cells; the weights are Lebesgue volumes.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Exercise
10.2.5, p. 107, poses the product formula for continuous factors on two intervals. The result
for Riemann integrable factors on nondegenerate boxes is derived here. -/
theorem product {R : Box ι} {S : Box κ} {f : (ι → ℝ) → ℝ} {g : (κ → ℝ) → ℝ} {a b : ℝ}
    (hf : HasIntegral R RI f V a) (hg : HasIntegral S RI g V b) :
    HasIntegral (R.blockProd S) RI (fun z => f (z ∘ Sum.inl) * g (z ∘ Sum.inr)) V (a * b) := by
  have h := integrable_riemann_mul ((lift_iff R S f).mpr hf.integrable)
    (right_lift R S hg.integrable)
  rw [← hf.integral_eq, ← hg.integral_eq, agrees hf.integrable, agrees hg.integrable]
  convert h.hasIntegral using 1; rw [agrees h]
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  have hpre : e ⁻¹' ((R : Set _) ×ˢ (S : Set _)) = (R.blockProd S : Set _) := by
    ext z; constructor
    · rintro ⟨hx, hy⟩ (i | j)
      · exact hx i
      · exact hy j
    · intro hz; exact ⟨fun i => hz (.inl i), fun j => hz (.inr j)⟩
  have hp := volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  have H := hp.setIntegral_preimage_emb e.measurableEmbedding
    (fun z => f z.1 * g z.2) ((R : Set _) ×ˢ (S : Set _))
  rw [hpre, Measure.volume_eq_prod, setIntegral_prod_mul] at H
  exact H.symm

end RiemannBlockFactors
