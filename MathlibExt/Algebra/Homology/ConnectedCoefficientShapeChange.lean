/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.ShapeCoefficientUniversality
public import MathlibExt.Algebra.Homology.ConnectedShapeCoefficientReconstruction
public import MathlibExt.Algebra.Homology.NoEdgeCoefficientObstructions

/-!
# Actual connected coefficient shape changes and small-shape obstructions

An actual edge-preserving map between loop-free connected shapes induces a genuine
equivalence on cochain-reader coefficient spaces. The proof transports the original
reconstructed coefficient. Small Unit/Bool no-edge maps show how dropping connectedness
loses injectivity or surjectivity on actual nonzero integer coefficients.

No expected equivalence, complex-reindexing functor, or original-functor fullness is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uJ uC vC uD vD

namespace CategoryTheory.NatTrans

section General

variable {ι : Type uI} {κ : Type uJ}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and `c,c'` be actual shapes. Suppose `c'` is loop-free and zigzag connected with chosen
index `j₀`. For any actual edge-preserving vertex map `f : ι → κ`, coefficient pullback
retains the one original coefficient:
\(f^*(\theta)=H_c(a_{j_0}):H_F^c\to H_G^c\).
The target shape `c` needs no loop-free or connectedness assumption for this formula.

Source: derived here from actual pullback readout and connected coefficient transport. -/
theorem pullbackShapeCoefficient_eq_native_of_connected
    (c : ComplexShape ι) (c' : ComplexShape κ) (hloop' : ∀ j, ¬ c'.Rel j j) (j₀ : κ)
    (hconn' : ∀ i j, Relation.EqvGen c'.Rel i j) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    pullbackShapeCoefficient c c' f hf θ = (shapeCoefficient c' θ j₀).mapHomologicalComplex c := by
  ext K i
  change (shapeCoefficient c' θ (f i)).app (K.X i) =
    (shapeCoefficient c' θ j₀).app (K.X i)
  exact congrArg (fun α : F ⟶ G => α.app (K.X i))
    (shapeCoefficient_eq_of_zigzag c' hloop' θ (hconn' (f i) j₀))

/-- In the preceding independent zero-morphism setting, if the source coefficient shape
`c'` is loop-free and connected, any two actual edge-preserving vertex maps `f,g` to it
give the same original coefficient pullback:
\(f^*(\theta)=g^*(\theta):H_F^c\to H_G^c\).
The original coefficient is independent of the vertex map; no map equality is assumed.

Source: derived here from the actual connected coefficient formula. -/
theorem pullbackShapeCoefficient_independent_of_connected
    (c : ComplexShape ι) (c' : ComplexShape κ) (hloop' : ∀ j, ¬ c'.Rel j j) (j₀ : κ)
    (hconn' : ∀ i j, Relation.EqvGen c'.Rel i j) (f g : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (hg : ∀ i j, c.Rel i j → c'.Rel (g i) (g j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    pullbackShapeCoefficient c c' f hf θ = pullbackShapeCoefficient c c' g hg θ := by
  exact (pullbackShapeCoefficient_eq_native_of_connected c c' hloop' j₀ hconn' f hf θ).trans
    (pullbackShapeCoefficient_eq_native_of_connected c c' hloop' j₀ hconn' g hg θ).symm

/-- Let independently universe-indexed `C,D` have zero morphisms and `F,G` preserve zero.
Let actual shapes `c,c'` be loop-free and zigzag connected with chosen indices `i₀,j₀`,
and let `f : ι → κ` be an ACTUAL edge-preserving map. Its original coefficient pullback
is a constructed equivalence:
\(f^*:\mathrm{Nat}(H_F^{c'},H_G^{c'})\cong\mathrm{Nat}(H_F^c,H_G^c)\).
The inverse reads the actual constant-test coefficient at `i₀` and extends it natively
to `c'`; both inverse laws are proved, with no assumed equivalence or fullness.

Source: constructed here from actual connected reconstruction and native pullback laws. -/
def connectedCoefficientShapeChangeEquiv
    (c : ComplexShape ι) (c' : ComplexShape κ)
    (hloop : ∀ i, ¬ c.Rel i i) (hloop' : ∀ j, ¬ c'.Rel j j) (i₀ : ι) (j₀ : κ)
    (hconn : ∀ i j, Relation.EqvGen c.Rel i j)
    (hconn' : ∀ i j, Relation.EqvGen c'.Rel i j) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) :
    (F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') ≃
      (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) where
  toFun θ := pullbackShapeCoefficient c c' f hf θ
  invFun θ := (shapeCoefficient c θ i₀).mapHomologicalComplex c'
  left_inv θ := by
    change (shapeCoefficient c (pullbackShapeCoefficient c c' f hf θ) i₀).mapHomologicalComplex c' =
      θ
    rw [pullbackShapeCoefficient_retains]
    calc
      (shapeCoefficient c' θ (f i₀)).mapHomologicalComplex c' =
          (shapeCoefficient c' θ j₀).mapHomologicalComplex c' :=
        congrArg (fun α : F ⟶ G => α.mapHomologicalComplex c')
          (shapeCoefficient_eq_of_zigzag c' hloop' θ (hconn' (f i₀) j₀))
      _ = θ := (mapHomologicalComplexConnectedEquiv c' hloop' j₀ hconn').apply_symm_apply θ
  right_inv θ := by
    calc
      pullbackShapeCoefficient c c' f hf ((shapeCoefficient c θ i₀).mapHomologicalComplex c') =
          (shapeCoefficient c θ i₀).mapHomologicalComplex c :=
        pullbackShapeCoefficient_native c c' f hf (shapeCoefficient c θ i₀)
      _ = θ := (mapHomologicalComplexConnectedEquiv c hloop i₀ hconn).apply_symm_apply θ

end General

private theorem unitNoEdge_no_loops :
    ∀ i : Unit, ¬ (ComplexShape.noEdgeCoefficientShape Unit).Rel i i := by
  intro i h
  cases h

private theorem unitNoEdge_connected (i j : Unit) :
    Relation.EqvGen (ComplexShape.noEdgeCoefficientShape Unit).Rel i j := by
  cases i
  cases j
  exact Relation.EqvGen.refl ()

/-- In `C = ModuleCat.{0} ℤ`, for the identity reader and actual no-edge shapes on `Unit`
and `Bool`, selecting degree false gives a noninjective coefficient pullback. The actual
mixed Bool coefficient `(2,3)` and the native uniform coefficient `(2,2)` have the same
selected degree, while the mixed coefficient has no single original native coefficient.

Source: derived here from actual coefficient readout and the genuine Bool obstruction. -/
theorem integerFalseDegreePullback_not_injective :
    ¬ Function.Injective (fun θ :
      (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool) ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool) =>
      pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Unit)
        (ComplexShape.noEdgeCoefficientShape Bool) (fun _ : Unit => false)
        (fun i j h => False.elim h) θ) := by
  intro h
  let α := ((2 : ℕ) • 𝟙 (𝟭 (ModuleCat.{0} ℤ)))
  have heq :
      pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Unit)
          (ComplexShape.noEdgeCoefficientShape Bool) (fun _ : Unit => false)
          (fun i j h => False.elim h) integerNoEdgeCoefficient =
        pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Unit)
          (ComplexShape.noEdgeCoefficientShape Bool) (fun _ : Unit => false)
          (fun i j h => False.elim h)
            (α.mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool)) := by
    apply NatTrans.ext
    funext K
    apply HomologicalComplex.hom_ext
    intro i
    cases i
    change (shapeCoefficient (ComplexShape.noEdgeCoefficientShape Bool)
      integerNoEdgeCoefficient false).app
        (K.X ()) =
      (shapeCoefficient (ComplexShape.noEdgeCoefficientShape Bool)
        (α.mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool)) false).app (K.X ())
    have ha : ∀ i j, (ComplexShape.noEdgeCoefficientShape Bool).Rel i j →
        integerNoEdgeCoefficientFamily i = integerNoEdgeCoefficientFamily j := by
      intro i j hij
      cases hij
    have hm := shapeCoefficient_mapHomologicalComplexFamily
      (ComplexShape.noEdgeCoefficientShape Bool)
      integerNoEdgeCoefficientFamily ha false
    change shapeCoefficient (ComplexShape.noEdgeCoefficientShape Bool)
      integerNoEdgeCoefficient false = α at hm
    rw [hm]
    rfl
  exact integerNoEdgeCoefficient_not_native ⟨α, h heq⟩

/-- In `C = ModuleCat.{0} ℤ`, for identity readers and actual no-edge shapes on `Bool`
and `Unit`, the collapse map sends every Bool vertex to the unique Unit vertex. Its
coefficient pullback is not surjective onto Bool reader transformations: the actual
nonzero mixed coefficient `(2,3)` cannot be obtained from the connected Unit shape.

Source: derived here from actual Unit connectedness and the genuine mixed coefficient. -/
theorem integerCollapseDegreePullback_not_surjective :
    ¬ Function.Surjective (fun θ :
      (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Unit) ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Unit) =>
      pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Bool)
        (ComplexShape.noEdgeCoefficientShape Unit) (fun _ : Bool => ())
        (fun i j h => False.elim h) θ) := by
  intro h
  obtain ⟨θ, hθ⟩ := h integerNoEdgeCoefficient
  let α := shapeCoefficient (ComplexShape.noEdgeCoefficientShape Unit) θ ()
  have hn :
      pullbackShapeCoefficient (ComplexShape.noEdgeCoefficientShape Bool)
          (ComplexShape.noEdgeCoefficientShape Unit) (fun _ : Bool => ())
          (fun i j h => False.elim h) θ =
        α.mapHomologicalComplex (ComplexShape.noEdgeCoefficientShape Bool) :=
    pullbackShapeCoefficient_eq_native_of_connected (ComplexShape.noEdgeCoefficientShape Bool)
      (ComplexShape.noEdgeCoefficientShape Unit) unitNoEdge_no_loops () unitNoEdge_connected
      (fun _ : Bool => ()) (fun i j h => False.elim h) θ
  exact integerNoEdgeCoefficient_not_native ⟨α, hθ.symm.trans hn⟩

end CategoryTheory.NatTrans
