/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.BoxIntegral.Integrability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Riemann integrals on a product box

The product uses disjoint coordinate blocks. The mixed and iterated integrals below are tagged
Riemann integrals; Lebesgue set integrals occur only in the proof.
-/

@[expose] public section

open Set Filter MeasureTheory Function

namespace BoxIntegral

variable {ι κ : Type} {R : Box ι} {S : Box κ}

/-- **Product of rectangular boxes in disjoint coordinate blocks.**
Given boxes $R$ and $S$ with strictly positive side lengths, form a box indexed by the disjoint
union of their coordinate sets. Its lower and upper corners restrict on each block to the lower
and upper corners of the corresponding factor. The box represents the product of intervals open
on the left and closed on the right, with both endpoints included in its closed counterpart.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Theorem 10.2.2
and the description of the coordinate split, p. 104. Definition 10.1.1, p. 91, allows closed
rectangles with zero side length; the disjoint-index, half-open construction for
nondegenerate sides is used here. -/
def Box.blockProd (R : Box ι) (S : Box κ) : Box (ι ⊕ κ) where
  lower := Sum.elim R.lower S.lower
  upper := Sum.elim R.upper S.upper
  lower_lt_upper := fun i => Sum.recOn i R.lower_lt_upper S.lower_lt_upper

variable [Fintype κ] {f : (ι → ℝ) → (κ → ℝ) → ℝ}

omit [Fintype κ] in
private theorem slice_cont (hf : ContinuousOn f.uncurry (Box.Icc R ×ˢ Box.Icc S))
    {x : ι → ℝ} (hx : x ∈ Box.Icc R) : ContinuousOn (f x) (Box.Icc S) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)

private theorem slice_eq (hf : ContinuousOn f.uncurry (Box.Icc R ×ˢ Box.Icc S))
    {x : ι → ℝ} (hx : x ∈ Box.Icc R) :
    integral S IntegrationParams.Riemann (f x) BoxAdditiveMap.volume = ∫ y in S, f x y := by
  unfold BoxAdditiveMap.volume
  exact ((slice_cont hf hx).hasBoxIntegral (volume : Measure (κ → ℝ))
    IntegrationParams.Riemann).integral_eq

/-- **Continuity of a Riemann box integral in the other coordinates.**
Let $R,S$ be boxes in finite real coordinate spaces with positive side lengths, and let
$\bar R,\bar S$ denote their closures. Let $f$ be real-valued and continuous on $\bar R\times\bar S$. Then $x\mapsto\int_S f(x,y)\,dy$ is
continuous on $\bar R$. The integral is a tagged Riemann box integral with tags in closed cells,
Lebesgue volume weights and uniformly shrinking mesh.

Source: Jiří Lebl, [*Basic Analysis I*, v6.3](https://www.jirka.org/ra/), §7.5, Proposition
7.5.12, p. 292, for the case of two intervals. The version for finite coordinate blocks is
derived here in the setting of *Basic Analysis II*, v6.3, §10.2, p. 106. -/
theorem continuousOn_riemann_box_integral [Finite ι]
    (hf : ContinuousOn f.uncurry (Box.Icc R ×ˢ Box.Icc S)) :
    ContinuousOn (fun x => integral S IntegrationParams.Riemann (f x) BoxAdditiveMap.volume)
      (Box.Icc R) := by
  let := Fintype.ofFinite ι
  apply ContinuousOn.congr (f := fun x => ∫ y in S, f x y) _ (fun x hx => slice_eq hf hx)
  obtain ⟨C, hC⟩ := (R.isCompact_Icc.prod S.isCompact_Icc).exists_bound_of_continuousOn hf
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro x hx
    exact (((slice_cont hf hx).integrableOn_compact S.isCompact_Icc).mono_set Box.coe_subset_Icc
      ).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem S.measurableSet_coe] with y hy using
      hC (x,y) ⟨hx, Box.coe_subset_Icc hy⟩
  · exact integrableOn_const (S.measure_coe_lt_top volume).ne
  · filter_upwards [ae_restrict_mem S.measurableSet_coe] with y hy
    exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, Box.coe_subset_Icc hy⟩)

variable [Fintype ι]

private theorem outer_eq_iterated (hf : ContinuousOn f.uncurry (Box.Icc R ×ˢ Box.Icc S)) :
    integral R IntegrationParams.Riemann
      (fun x => integral S IntegrationParams.Riemann (f x) BoxAdditiveMap.volume)
      BoxAdditiveMap.volume = ∫ x in R, ∫ y in S, f x y := by
  trans ∫ x in R, integral S IntegrationParams.Riemann (f x) BoxAdditiveMap.volume
  · exact ((continuousOn_riemann_box_integral hf).hasBoxIntegral (volume : Measure (ι → ℝ))
      IntegrationParams.Riemann).integral_eq
  apply setIntegral_congr_fun R.measurableSet_coe
  exact fun x hx => slice_eq hf (Box.coe_subset_Icc hx)

/-- **Fubini’s formula for a continuous function on a product of boxes.**
Let $R,S$ be boxes with finitely many real coordinates and positive side lengths, and let
$\bar R,\bar S$ be their closures. The product box pairs a point of $R$ with a point of $S$ in
two disjoint coordinate blocks. If $f$ is real-valued and continuous on $\bar R\times\bar S$,
the tagged Riemann integral over the product box equals both iterated tagged Riemann integrals: first integrate over $S$ and then $R$, or over $R$ and then
$S$. The product input is split into its two coordinate blocks. All integrals use Lebesgue volume
weights, closed-cell tags, and uniformly shrinking mesh.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.2, Theorems
10.2.2–10.2.3 and the continuous-integrand formula following Theorem 10.2.3, pp. 104–106. The
source uses closed rectangles and Darboux integrals; the nondegenerate tagged-box form is derived
here. No assertion about nonintegrable sections of a discontinuous integrand is made. -/
theorem riemann_integral_blockProd_eq_iterated
    (hf : ContinuousOn f.uncurry (Box.Icc R ×ˢ Box.Icc S)) :
    let V := integral (R.blockProd S) IntegrationParams.Riemann
      (fun z => f (z ∘ Sum.inl) (z ∘ Sum.inr)) BoxAdditiveMap.volume
    V = integral R IntegrationParams.Riemann
      (fun x => integral S IntegrationParams.Riemann (f x) BoxAdditiveMap.volume)
      BoxAdditiveMap.volume ∧
    V = integral S IntegrationParams.Riemann
      (fun y => integral R IntegrationParams.Riemann (fun x => f x y) BoxAdditiveMap.volume)
      BoxAdditiveMap.volume := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
  have he : Continuous e := by
    change Continuous (fun z : ι ⊕ κ → ℝ => (z ∘ Sum.inl, z ∘ Sum.inr))
    exact (continuous_pi (fun i => continuous_apply _)).prodMk
      (continuous_pi (fun j => continuous_apply _))
  have hmap : MapsTo e (Box.Icc (R.blockProd S)) (Box.Icc R ×ˢ Box.Icc S) :=
    fun z hz => ⟨⟨fun i => hz.1 (.inl i), fun i => hz.2 (.inl i)⟩,
      ⟨fun j => hz.1 (.inr j), fun j => hz.2 (.inr j)⟩⟩
  have hpre : e ⁻¹' ((R : Set (ι → ℝ)) ×ˢ (S : Set (κ → ℝ))) = (R.blockProd S : Set _) := by
    ext z
    constructor
    · rintro ⟨hR,hS⟩ (i | j)
      · exact hR i
      · exact hS j
    · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  have hfull := ((hf.comp he.continuousOn hmap).hasBoxIntegral volume
    IntegrationParams.Riemann).integral_eq
  have heq := (volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
    ).setIntegral_preimage_emb e.measurableEmbedding f.uncurry ((R : Set _) ×ˢ (S : Set _))
  change (∫ z in e ⁻¹' ((R : Set _) ×ˢ (S : Set _)), f.uncurry (e z)) = _ at heq
  rw [hpre] at heq
  have hint : IntegrableOn f.uncurry ((R : Set _) ×ˢ (S : Set _)) (volume.prod volume) :=
    (hf.integrableOn_compact (R.isCompact_Icc.prod S.isCompact_Icc)).mono_set
      (prod_mono Box.coe_subset_Icc Box.coe_subset_Icc)
  have hiter := setIntegral_prod f.uncurry hint
  have hswap := integral_integral_swap (f := f) (μ := volume.restrict (R : Set _))
    (ν := volume.restrict (S : Set _)) (by rwa [Measure.prod_restrict])
  have hf' : ContinuousOn (fun z : (κ → ℝ) × (ι → ℝ) => f z.2 z.1) (Box.Icc S ×ˢ Box.Icc R) :=
    hf.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩)
  dsimp only
  constructor
  · exact hfull.trans (heq.trans (hiter.trans (outer_eq_iterated hf).symm))
  · exact hfull.trans (heq.trans (hiter.trans (hswap.trans (outer_eq_iterated hf').symm)))

end BoxIntegral
