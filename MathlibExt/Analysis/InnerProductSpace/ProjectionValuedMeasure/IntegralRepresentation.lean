/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Analysis.InnerProductSpace.ProjectionValuedMeasure.Integral

/-!
# The unital star representation of bounded spectral integration

For a PVM `E` on a measurable space `X`, acting on a complete complex Hilbert space `H`, bounded
spectral integration is the unital complex star homomorphism `f ↦ I_E(f)=∫ f dE`. It satisfies
`I_E(f k)=I_E(f)I_E(k)`, `I_E(conj f)=I_E(f)*` and `I_E(1)=I`.

Thus all these spectral integrals commute, and each is a normal operator. Uniform convergence of
functions along any filter implies operator-norm convergence of their integrals. No regularity,
separability or nonempty space assumption is made. The result is Conway, A Course in Functional
Analysis, Chapter IX, §1, Proposition 1.12, for bounded measurable functions on arbitrary
measurable spaces.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

open MathlibExt.MeasureTheory.Function

namespace MathlibExt.Analysis.InnerProductSpace
namespace ProjectionValuedMeasure

noncomputable section

universe u v

variable {X : Type u} {H : Type v}
variable [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem ofSimpleFunc_eq_sum_indicatorConst (f : SimpleFunc X ℂ) :
    BoundedMeasurableFunction.ofSimpleFunc f =
      ∑ c ∈ f.range, BoundedMeasurableFunction.indicatorConst
        (f ⁻¹' {c}) (f.measurableSet_fiber c) c := by
  classical
  apply Subtype.ext
  apply lp.ext
  funext x
  change BoundedMeasurableFunction.ofSimpleFunc f x =
    (∑ c ∈ f.range, BoundedMeasurableFunction.indicatorConst
      (f ⁻¹' {c}) (f.measurableSet_fiber c) c) x
  have hsum := congrArg (fun q : lp (fun _ : X ↦ ℂ) ⊤ ↦ q x)
    (map_sum (boundedMeasurableFunctions X).subtype
      (fun c ↦ BoundedMeasurableFunction.indicatorConst
        (f ⁻¹' {c}) (f.measurableSet_fiber c) c) f.range)
  have hsum_apply :
      (∑ c ∈ f.range, BoundedMeasurableFunction.indicatorConst
        (f ⁻¹' {c}) (f.measurableSet_fiber c) c) x =
      ∑ c ∈ f.range, (f ⁻¹' {c}).indicator (fun _ ↦ c) x := by
    simpa only [StarSubalgebra.subtype_apply, lp.coeFn_sum, Finset.sum_apply,
      BoundedMeasurableFunction.indicatorConst_apply] using hsum
  rw [BoundedMeasurableFunction.ofSimpleFunc_apply, hsum_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro c hc hcf
    simp [hcf.symm]
  · exact fun hnot ↦ (hnot (f.mem_range_self x)).elim

private theorem star_indicatorConst (s : Set X) (hs : MeasurableSet s) (c : ℂ) :
    star (BoundedMeasurableFunction.indicatorConst s hs c) =
      BoundedMeasurableFunction.indicatorConst s hs (star c) := by
  apply Subtype.ext
  apply lp.ext
  funext x
  change star (BoundedMeasurableFunction.indicatorConst s hs c x) = _
  by_cases hx : x ∈ s <;> simp [BoundedMeasurableFunction.indicatorConst_apply, hx]

private theorem indicatorConst_mul (s t : Set X) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (c d : ℂ) :
    BoundedMeasurableFunction.indicatorConst s hs c *
        BoundedMeasurableFunction.indicatorConst t ht d =
      BoundedMeasurableFunction.indicatorConst (s ∩ t) (hs.inter ht) (c * d) := by
  apply Subtype.ext
  apply lp.ext
  funext x
  change BoundedMeasurableFunction.indicatorConst s hs c x *
      BoundedMeasurableFunction.indicatorConst t ht d x = _
  by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;>
    simp [BoundedMeasurableFunction.indicatorConst_apply, hxs, hxt]

/-- **Finite additivity of spectral integration.** Let `X` be a measurable space, `H` a complete
complex Hilbert space and `E` a projection-valued measure on `X` acting on `H`. For a finite index
set `s` and bounded measurable functions `φ i`, `I_E(∑ i ∈ s, φ i) = ∑ i ∈ s, I_E(φ i)`. -/
private theorem spectralIntegral_sum (E : ProjectionValuedMeasure X H) {ι : Type*} (s : Finset ι)
    (φ : ι → BoundedMeasurableFunction X) :
    spectralIntegral E (∑ i ∈ s, φ i) = ∑ i ∈ s, spectralIntegral E (φ i) := by
  simpa only [spectralIntegralCLM_apply] using map_sum (spectralIntegralCLM E) φ s

private theorem spectralIntegral_star_ofSimpleFunc
    (E : ProjectionValuedMeasure X H) (f : SimpleFunc X ℂ) :
    spectralIntegral E (star (BoundedMeasurableFunction.ofSimpleFunc f)) =
      star (spectralIntegral E (BoundedMeasurableFunction.ofSimpleFunc f)) := by
  classical
  calc
    spectralIntegral E (star (BoundedMeasurableFunction.ofSimpleFunc f)) =
        spectralIntegral E
          (∑ c ∈ f.range, BoundedMeasurableFunction.indicatorConst
            (f ⁻¹' {c}) (f.measurableSet_fiber c) (star c)) := by
      congr 1
      rw [ofSimpleFunc_eq_sum_indicatorConst, star_sum]
      apply Finset.sum_congr rfl
      intro c hc
      exact star_indicatorConst (f ⁻¹' {c}) (f.measurableSet_fiber c) c
    _ = ∑ c ∈ f.range, star c • E (f ⁻¹' {c}) := by
      simp only [spectralIntegral_sum, spectralIntegral_indicatorConst]
    _ = star (simpleSpectralIntegral E f) := by
      rw [simpleSpectralIntegral, star_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [star_smul, (E.isStarProjection (f ⁻¹' {c})).isSelfAdjoint.star_eq]
    _ = star (spectralIntegral E (BoundedMeasurableFunction.ofSimpleFunc f)) := by
      rw [spectralIntegral_ofSimpleFunc]

private theorem smul_projection_mul_smul_projection
    (E : ProjectionValuedMeasure X H) (s t : Set X)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (c d : ℂ) :
    (c • E s) * (d • E t) = (c * d) • E (s ∩ t) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← E.inter s hs t ht]

private theorem simpleSpectralIntegral_mul
    (E : ProjectionValuedMeasure X H) (f g : SimpleFunc X ℂ) :
    simpleSpectralIntegral E f * simpleSpectralIntegral E g =
      ∑ c ∈ f.range, ∑ d ∈ g.range,
        (c * d) • E ((f ⁻¹' {c}) ∩ (g ⁻¹' {d})) := by
  classical
  rw [simpleSpectralIntegral, simpleSpectralIntegral, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact smul_projection_mul_smul_projection E _ _
    (f.measurableSet_fiber c) (g.measurableSet_fiber d) c d

private theorem spectralIntegral_mul_ofSimpleFunc
    (E : ProjectionValuedMeasure X H) (f g : SimpleFunc X ℂ) :
    spectralIntegral E
        (BoundedMeasurableFunction.ofSimpleFunc f *
          BoundedMeasurableFunction.ofSimpleFunc g) =
      spectralIntegral E (BoundedMeasurableFunction.ofSimpleFunc f) *
        spectralIntegral E (BoundedMeasurableFunction.ofSimpleFunc g) := by
  classical
  calc
    spectralIntegral E
        (BoundedMeasurableFunction.ofSimpleFunc f *
          BoundedMeasurableFunction.ofSimpleFunc g) =
        spectralIntegral E
          (∑ c ∈ f.range, ∑ d ∈ g.range,
            BoundedMeasurableFunction.indicatorConst
              ((f ⁻¹' {c}) ∩ (g ⁻¹' {d}))
              ((f.measurableSet_fiber c).inter (g.measurableSet_fiber d)) (c * d)) := by
      congr 1
      rw [ofSimpleFunc_eq_sum_indicatorConst, ofSimpleFunc_eq_sum_indicatorConst,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      exact indicatorConst_mul _ _ (f.measurableSet_fiber c)
        (g.measurableSet_fiber d) c d
    _ = ∑ c ∈ f.range, ∑ d ∈ g.range,
        (c * d) • E ((f ⁻¹' {c}) ∩ (g ⁻¹' {d})) := by
      simp only [spectralIntegral_sum, spectralIntegral_indicatorConst]
    _ = simpleSpectralIntegral E f * simpleSpectralIntegral E g :=
      (simpleSpectralIntegral_mul E f g).symm
    _ = spectralIntegral E (BoundedMeasurableFunction.ofSimpleFunc f) *
        spectralIntegral E (BoundedMeasurableFunction.ofSimpleFunc g) := by
      rw [spectralIntegral_ofSimpleFunc, spectralIntegral_ofSimpleFunc]

private theorem denseRange_ofSimpleFunc :
    DenseRange (BoundedMeasurableFunction.ofSimpleFunc :
      SimpleFunc X ℂ → BoundedMeasurableFunction X) := by
  rw [Metric.denseRange_iff]
  intro phi epsilon hepsilon
  obtain ⟨f, hf⟩ := BoundedMeasurableFunction.exists_simpleFunc_norm_sub_lt phi hepsilon
  refine ⟨f, ?_⟩
  simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hf

/-- Let `X` be a measurable space, `H` a complete complex Hilbert space and `E` a
projection-valued measure on `X` acting on `H`. Bounded spectral integration `φ ↦ I_E(φ)` is
continuous from bounded measurable functions to `H →L[ℂ] H`. -/
private theorem continuous_spectralIntegral (E : ProjectionValuedMeasure X H) :
    Continuous (spectralIntegral E) :=
  funext (spectralIntegralCLM_apply E) ▸ (spectralIntegralCLM E).continuous

/-- **Adjoint preservation by spectral integration.** Let `X` be a measurable space and `H` a
complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a strongly
countably additive PVM. Write `μ_(g,h)(s)=⟨h,E(s)g⟩` for its scalar coefficient measures.
For bounded measurable `f : X → ℂ`, let `I_E(f)=∫ f dE` be the bounded operator integral.
`I_E(conj f)=I_E(f)*`, where the function star is pointwise complex conjugation and the
operator star is the Hilbert adjoint. -/
theorem spectralIntegral_star
    (E : ProjectionValuedMeasure X H) (phi : BoundedMeasurableFunction X) :
    spectralIntegral E (star phi) = star (spectralIntegral E phi) := by
  have hstar : Continuous (star : BoundedMeasurableFunction X →
      BoundedMeasurableFunction X) := by
    exact continuous_induced_rng.2
      (continuous_subtype_val : Continuous (Subtype.val :
        BoundedMeasurableFunction X → lp (fun _ : X ↦ ℂ) ⊤)).star
  have hI := continuous_spectralIntegral E
  exact (denseRange_ofSimpleFunc (X := X)).induction_on phi
    (isClosed_eq (hI.comp hstar) (continuous_star.comp hI))
    (spectralIntegral_star_ofSimpleFunc E)

/-- **Product preservation by spectral integration.** Let `X` be a measurable space and `H` a
complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a strongly
countably additive PVM. Write `μ_(g,h)(s)=⟨h,E(s)g⟩` for its scalar coefficient measures.
For bounded measurable `f : X → ℂ`, let `I_E(f)=∫ f dE` be the bounded operator integral.
for bounded measurable `f,k`, `I_E(f*k)=I_E(f)*I_E(k)`; multiplication of functions is
pointwise and of operators is composition. -/
theorem spectralIntegral_mul
    (E : ProjectionValuedMeasure X H) (phi psi : BoundedMeasurableFunction X) :
    spectralIntegral E (phi * psi) = spectralIntegral E phi * spectralIntegral E psi := by
  have hI := continuous_spectralIntegral E
  exact (denseRange_ofSimpleFunc (X := X)).induction_on₂
    (isClosed_eq (hI.comp (continuous_fst.mul continuous_snd))
      ((hI.comp continuous_fst).mul (hI.comp continuous_snd)))
    (spectralIntegral_mul_ofSimpleFunc E) phi psi

/-- **Spectral integral of the constant function one.** Let `X` be a measurable space and `H`
a complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a strongly
countably additive PVM. `I_E(1)=I_H`, since `E(X)=I_H`. -/
@[simp]
theorem spectralIntegral_one (E : ProjectionValuedMeasure X H) :
    spectralIntegral E (1 : BoundedMeasurableFunction X) = 1 := by
  calc
    spectralIntegral E (1 : BoundedMeasurableFunction X) =
        spectralIntegral E
          (BoundedMeasurableFunction.indicator (Set.univ : Set X) MeasurableSet.univ) := by
      rw [BoundedMeasurableFunction.indicator_univ]
    _ = E Set.univ := spectralIntegral_indicator E Set.univ MeasurableSet.univ
    _ = 1 := E.univ

/-- **Unital star homomorphism of bounded spectral integration.** Let `X` be a measurable
space and `H` a complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a
strongly countably additive PVM. Write `μ_(g,h)(s)=⟨h,E(s)g⟩` for its scalar coefficient
measures. For bounded measurable `f : X → ℂ`, let `I_E(f)=∫ f dE` be the bounded operator
integral. `spectralIntegralStarAlgHom E` is the unital complex star homomorphism from
bounded measurable functions on `X` to `B(H)`, with value `f ↦ I_E(f)`. -/
@[no_expose]
noncomputable def spectralIntegralStarAlgHom (E : ProjectionValuedMeasure X H) :
    BoundedMeasurableFunction X →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := spectralIntegral E
  map_one' := spectralIntegral_one E
  map_mul' := spectralIntegral_mul E
  map_zero' := by
    simpa only [spectralIntegralCLM_apply] using (spectralIntegralCLM E).map_zero
  map_add' := spectralIntegral_add E
  commutes' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, spectralIntegral_smul, spectralIntegral_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' := spectralIntegral_star E

@[simp]
theorem spectralIntegralStarAlgHom_apply
    (E : ProjectionValuedMeasure X H) (phi : BoundedMeasurableFunction X) :
    spectralIntegralStarAlgHom E phi = spectralIntegral E phi := by
  rfl

/-- **Commutation of two bounded spectral integrals.** Let `X` be a measurable space and `H` a
complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a strongly
countably additive PVM. Write `μ_(g,h)(s)=⟨h,E(s)g⟩` for its scalar coefficient measures.
For bounded measurable `f : X → ℂ`, let `I_E(f)=∫ f dE` be the bounded operator integral.
for bounded measurable `f,k`, `I_E(f)I_E(k)=I_E(k)I_E(f)`. -/
theorem spectralIntegral_commute
    (E : ProjectionValuedMeasure X H) (phi psi : BoundedMeasurableFunction X) :
    Commute (spectralIntegral E phi) (spectralIntegral E psi) := by
  change Commute (spectralIntegralStarAlgHom E phi) (spectralIntegralStarAlgHom E psi)
  exact (Commute.all phi psi).map (spectralIntegralStarAlgHom E)

/-- **Normality of bounded spectral integrals.** Let `X` be a measurable space and `H` a
complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a strongly
countably additive PVM. Write `μ_(g,h)(s)=⟨h,E(s)g⟩` for its scalar coefficient measures.
For bounded measurable `f : X → ℂ`, let `I_E(f)=∫ f dE` be the bounded operator integral.
the bounded operator `I_E(f)` is normal: `I_E(f)* I_E(f)=I_E(f) I_E(f)*`. -/
theorem spectralIntegral_isStarNormal
    (E : ProjectionValuedMeasure X H) (phi : BoundedMeasurableFunction X) :
    IsStarNormal (spectralIntegral E phi) := by
  constructor
  rw [← spectralIntegral_star E phi]
  exact spectralIntegral_commute E (star phi) phi

/-- **Uniform limits give operator-norm spectral limits.** Let `X` be a measurable space and
`H` a complete complex Hilbert space. Let `E : ProjectionValuedMeasure X H` be a strongly
countably additive PVM. let `l` be any filter on an index type, `f_i` bounded measurable
functions and `f` their limit in supremum norm along `l`. Then `I_E(f_i) → I_E(f)` in
operator norm along the same filter. -/
theorem tendsto_spectralIntegral {I : Type*} {l : Filter I}
    (E : ProjectionValuedMeasure X H) {phi : I → BoundedMeasurableFunction X}
    {psi : BoundedMeasurableFunction X} (hphi : Tendsto phi l (𝓝 psi)) :
    Tendsto (fun i ↦ spectralIntegral E (phi i)) l (𝓝 (spectralIntegral E psi)) := by
  simpa only [Function.comp_def, spectralIntegralCLM_apply] using
    ((spectralIntegralCLM E).continuous.tendsto psi).comp hphi

end

end ProjectionValuedMeasure
end MathlibExt.Analysis.InnerProductSpace
