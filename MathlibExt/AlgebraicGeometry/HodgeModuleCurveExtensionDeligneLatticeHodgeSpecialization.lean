/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtensionConstantCoefficient

/-!
# Specialization of the completed Hodge lattice

For a finite-dimensional rational polarized period variation of weight `w` with
`0 < b` and `(T - 1)^b = 0` for the rational deck operator `T`, assume that its
untwisted period filtration extends holomorphically to the disk in the fixed
coordinates. In each left filtration degree `p`, the constant coefficients of
the completed Hodge lattice form exactly the extended fiber in degree `-p` at
zero. This is a local calculation from the supplied holomorphic extension, not
an existence theorem for that extension.

## References

* Morihiko Saito, *Modules de Hodge Polarisables*, Publ. Res. Inst. Math. Sci.
  24 (1988), no. 6, 849–995, §3.2, https://doi.org/10.2977/prims/1195173930.
* Christian Schnell, *An overview of Morihiko Saito's theory of mixed Hodge modules*,
  in *Representation Theory, Automorphic Forms & Complex Geometry: A Tribute to
  Wilfried Schmid*, International Press, 2020, 27–80, §§9 and 18,
  https://www.math.stonybrook.edu/~cschnell/pdf/papers/sanya.pdf.
  These sections describe the limit filtration on nearby cycles and the extension
  from the Deligne lattice. The calculation here starts after the extension is given.
* Wilfried Schmid, *Variation of Hodge Structure: The Singularities of the Period Mapping*,
  Invent. Math. 22 (1973), 211–319, §4, for the nilpotent-orbit background of the limit
  filtration discussed in Schnell §9. The local calculation does not use that theorem.
-/

public noncomputable section

open CategoryTheory
open MathlibExt.Geometry.RationalHodgeStructures
open MathlibExt.Geometry.LimitingHodgeStructures

namespace MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

private theorem constantCoefficient_taylor {V : ModuleCat.{0} ℚ}
    (C : RationalComplexification V) {r : ℕ}
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r))
    (s : ℂ → EuclideanSpace ℂ (Fin r)) :
    constantCoefficient C e (latticeEmbedding r (taylorSection s)) = e.symm (s 0) := by
  apply e.injective
  apply PiLp.ext
  intro i
  rw [constantCoefficient_latticeEmbedding_apply, e.apply_symm_apply]
  simp [taylorSection, PowerSeries.constantCoeff_mk, iteratedDeriv_zero]

/-- **Specialization of the completed Hodge lattice.**

Let `H` be a polarized period variation of weight `w` on the complexification of a
finite-dimensional rational space, with `0 < b` and `(T - 1)^b = 0` for its rational deck
operator `T`. Let `E` be a given holomorphic extension of the untwisted period filtration
to the unit disk. For each integer left filtration degree `p`, the constant coefficients
of the completed Hodge lattice in degree `p` form exactly the fiber of `E` at zero in Hodge
degree `-p`. The extension `E` is a hypothesis; this theorem does not prove its existence. -/
public theorem deligne_lattice_hodge_specialization
    (V : ModuleCat.{0} ℚ) [FiniteDimensional ℚ V]
    (C : RationalComplexification V) (r : ℕ)
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r)) (w : ℤ)
    (H : PolarizedPeriodVariation C e w) (b : ℕ) (hb : 0 < b)
    (hT : (H.rationalDeck.toLinearMap - 1) ^ b = 0)
    (E : PeriodExtension C e H b) (p : ℤ) :
    ((hodgeLattice C e H b E p).restrictScalars ℂ).map (constantCoefficient C e) = E.F 0 (-p) := by
  -- Unipotence identifies the model; the fiber calculation only needs the given extension.
  have _ := hb
  have _ := hT
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    change v ∈ hodgeLattice C e H b E p at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨ε, hε, _, s, _, hsF, rfl⟩ := hv
      rw [constantCoefficient_taylor]
      exact hsF 0 (Metric.mem_ball_self hε)
    | zero => simp
    | add x y hx hy ihx ihy =>
      rw [map_add]
      exact (E.F 0 (-p)).add_mem ihx ihy
    | smul a x hx ih =>
      have hxL : x ∈ deligneLattice r := hodgeLattice_le_lattice C e H b E p hx
      obtain ⟨q, rfl⟩ := LinearMap.mem_range.mp hxL
      have hsmul : constantCoefficient C e (a • latticeEmbedding r q) =
          PowerSeries.constantCoeff a • constantCoefficient C e (latticeEmbedding r q) := by
        apply e.injective
        apply PiLp.ext
        intro i
        rw [← (latticeEmbedding r).map_smul]
        simp only [constantCoefficient_latticeEmbedding_apply, e.map_smul, Pi.smul_apply,
          PiLp.smul_apply, smul_eq_mul, map_mul]
      rw [hsmul]
      exact (E.F 0 (-p)).smul_mem _ ih
  · apply (Submodule.map_le_map_iff_of_injective (f := e.toLinearMap) e.injective _ _).mp
    obtain ⟨ε, hε, hεU, n, s, hs, hspan⟩ := E.holomorphic 0 (by simp) (-p)
    rw [(hspan 0 (Metric.mem_ball_self hε)).2]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hsF (t : ℂ) (ht : t ∈ Metric.ball 0 ε) : e.symm (s i t) ∈ E.F t (-p) := by
      have hst : s i t ∈ (E.F t (-p)).map e.toLinearMap := by
        rw [(hspan t ht).2]
        exact Submodule.subset_span ⟨i, rfl⟩
      obtain ⟨v, hv, hvs⟩ := Submodule.mem_map.mp hst
      rwa [← hvs, LinearEquiv.coe_coe, e.symm_apply_apply]
    have hi : latticeEmbedding r (taylorSection (s i)) ∈ hodgeLattice C e H b E p :=
      Submodule.subset_span ⟨ε, hε, hεU, s i, hs i, hsF, rfl⟩
    exact Submodule.mem_map.mpr ⟨_, Submodule.mem_map.mpr ⟨_, hi, rfl⟩,
      by rw [LinearEquiv.coe_coe, constantCoefficient_taylor, e.apply_symm_apply]⟩

end MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
