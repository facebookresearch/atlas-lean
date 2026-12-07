/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeBaseChange
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ChartAtInfinityFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# The projective Weierstrass curve is flat and locally of finite presentation

Let `W` be a Weierstrass curve over a commutative ring `R`. The structure morphism
`Proj S_W ⟶ Spec R` of the projective curve (the zero scheme of
`Y² Z + a₁ X Y Z + a₃ Y Z² - X³ - a₂ X² Z - a₄ X Z² - a₆ Z³` in `ℙ²_R`) is flat and locally of
finite presentation (`WeierstrassCurve.flat_projectiveSchemeToSpec`,
`WeierstrassCurve.locallyOfFinitePresentation_projectiveSchemeToSpec`), and its fibre over a
point of `Spec R` is the projective curve of the reduced equation
(`WeierstrassCurve.fibreIso`). The proof uses the cover of `Proj S_W` by the charts `Z ≠ 0`
(`Spec A_W`, free over `R`) and `Y ≠ 0` (`Spec B_W`, free over `R`).

## References

* B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, p. 2.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The two charts `Z ≠ 0` and `Y ≠ 0` cover the projective Weierstrass curve. -/
theorem opensRange_affineChart_sup_opensRange_chartAtInfinity :
    W.affineChart.opensRange ⊔ W.chartAtInfinity.opensRange = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [opensRange_affineChart, opensRange_chartAtInfinity]
  by_cases hx : x ∈ Proj.basicOpen W.projectiveGrading (W.projectiveCoordinate 2)
  · exact Or.inl hx
  · exact Or.inr (W.mem_basicOpen_one_of_notMem_basicOpen_two x hx)

/-- A property of morphisms that is local on the source and holds for `Spec A_W ⟶ Spec R` and
`Spec B_W ⟶ Spec R` holds for the projective Weierstrass curve. -/
private lemma of_charts (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    [P.IsStableUnderComposition]
    (hOI : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f], P f)
    (hA : P (Spec.map (CommRingCat.ofHom (algebraMap R W.toAffine.CoordinateRing))))
    (hB : P (Spec.map (CommRingCat.ofHom (algebraMap R W.CoordinateRingAtInfinity)))) :
    P W.projectiveSchemeToSpec := by
  have key : ∀ {A : CommRingCat} (g : Spec A ⟶ W.ProjectiveScheme) [IsOpenImmersion g],
      P (g ≫ W.projectiveSchemeToSpec) → P (g.opensRange.ι ≫ W.projectiveSchemeToSpec) := by
    intro A g _ hg
    have e : g.isoOpensRange.inv ≫ g = g.opensRange.ι :=
      (Iso.inv_comp_eq _).mpr (Scheme.Hom.isoOpensRange_hom_ι g).symm
    rw [← e, Category.assoc]
    exact P.comp_mem _ _ (hOI _) hg
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (fun b : Bool => if b then W.affineChart.opensRange else W.chartAtInfinity.opensRange) ?_ ?_
  · rw [iSup_bool_eq]
    exact W.opensRange_affineChart_sup_opensRange_chartAtInfinity
  · rintro (_ | _)
    · exact key _ (by rw [chartAtInfinity_projectiveSchemeToSpec]; exact hB)
    · exact key _ (by rw [affineChart_projectiveSchemeToSpec]; exact hA)

/-- **The projective Weierstrass curve is flat.** For a Weierstrass curve `W` (of any
discriminant) over a commutative ring `R`, the structure morphism `Proj S_W ⟶ Spec R` is flat:
it is so on the chart `Z ≠ 0`, where `A_W` is free over `R` (Mathlib), and on the chart `Y ≠ 0`,
where `B_W` is free over `R` (the `Module.Free R W.CoordinateRingAtInfinity` instance), hence flat
(`WeierstrassCurve.flat_coordinateRingAtInfinity`). The source states this for `R` a discrete
valuation ring, which is not used.

Source: B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
<http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, p. 2 ("the monicity of the
leading terms in (2.1) implies that they are `R`-flat"). -/
instance flat_projectiveSchemeToSpec : Flat W.projectiveSchemeToSpec := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat) (Q := @RingHom.Flat)
  refine W.of_charts @Flat (fun f _ => inferInstance) ?_ ?_ <;>
  · rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- **The projective Weierstrass curve is locally of finite presentation.** For a Weierstrass
curve `W` over a commutative ring `R`, the structure morphism `Proj S_W ⟶ Spec R` is locally of
finite presentation: `A_W` and `B_W` are finitely presented `R`-algebras. (It is also
quasi-compact, being proper (`WeierstrassCurve.isProper_projectiveSchemeToSpec`); this statement
gives only the local property.)

Source: B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
<http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, p. 2. -/
instance locallyOfFinitePresentation_projectiveSchemeToSpec :
    LocallyOfFinitePresentation W.projectiveSchemeToSpec := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
    (Q := @RingHom.FinitePresentation)
  refine W.of_charts @LocallyOfFinitePresentation (fun f _ => inferInstance) ?_ ?_ <;>
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- **The fibres of the projective Weierstrass curve.** For a Weierstrass curve `W` over a
commutative ring `R` and a prime `p` of `R`, the fibre of `Proj S_W ⟶ Spec R` over `p`, the
pullback along `Spec κ(p) ⟶ Spec R`, is isomorphic over `Spec κ(p)` to the projective curve of
the image `W_{κ(p)}` of the equation (`WeierstrassCurve.baseChangeIso`).

Source: B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
<http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, p. 2. -/
noncomputable def fibreIso (p : Ideal R) [p.IsPrime] :
    pullback W.projectiveSchemeToSpec
        (Spec.map (CommRingCat.ofHom (algebraMap R p.ResidueField))) ≅
      (W.baseChange p.ResidueField).ProjectiveScheme :=
  (W.baseChangeIso p.ResidueField).symm

/-- The fibre isomorphism `fibreIso` is over `Spec κ(p)`: followed by the structure morphism of
`W_{κ(p)}`, it is the second projection of the fibre product. -/
theorem fibreIso_hom_projectiveSchemeToSpec (p : Ideal R) [p.IsPrime] :
    (W.fibreIso p).hom ≫ (W.baseChange p.ResidueField).projectiveSchemeToSpec =
      pullback.snd _ _ := by
  rw [fibreIso, Iso.symm_hom, Iso.inv_comp_eq, baseChangeIso_hom_snd]

end WeierstrassCurve
