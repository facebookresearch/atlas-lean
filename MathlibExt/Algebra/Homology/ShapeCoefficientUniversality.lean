/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.ShapeCoefficientClassification
public import MathlibExt.Algebra.Homology.LoopCoefficientObstruction

/-!
# Universal coefficient parts and actual shape pullbacks

Constant-test coefficients agree along every edge, including a self-loop by reflexivity.
Their actual family map defines an idempotent projection for any shape. It recovers the
whole transformation on the loop-free branch. An actual edge-preserving vertex map
pulls back these coefficients, with strict composition and native-coefficient compatibility.

Identity shape pullback is the coefficient projection; it is not asserted to recover a
differential-dependent transformation at a self-loop.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uJ uK uC vC uD vD

namespace CategoryTheory.NatTrans

variable {ι : Type uI} {κ : Type uJ} {λ : Type uK}
  {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G H : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [H.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and `c` be any complex shape. For an actual `θ : H_F ⟶ H_G`, its constant-test coefficients
agree along every actual edge: \(c.\mathrm{Rel}(i,j)\Rightarrow a_i=a_j:F\to G\).
Distinct endpoints use the actual identity-edge test; equal endpoints use reflexivity.
No global self-loop exclusion or connectedness is assumed.

Source: derived here from the original nonloop-edge coefficient equation. -/
theorem shapeCoefficient_eq_of_edge (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    {i j : ι} (hij : c.Rel i j) : shapeCoefficient c θ i = shapeCoefficient c θ j := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  · exact shapeCoefficient_eq_of_nonloop_edge c θ i j hij h

/-- In the same independently universe-indexed zero-morphism setting with zero-preserving
`F,G`, for any shape `c` and actual `θ : H_F ⟶ H_G`, its original coefficient part is the
constructed family map \(\pi_c(\theta)=A_{(a_i)}:H_F\to H_G\), where `a_i` is the
actual constant-test coefficient. This defines a map on every shape without an assumed
reconstruction or equivalence result.

Source: constructed here from actual coefficient extraction and edge agreement. -/
def shapeCoefficientProjection (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c :=
  mapHomologicalComplexFamily c (fun i => shapeCoefficient c θ i) (by
    intro i j hij
    exact shapeCoefficient_eq_of_edge c θ hij)

/-- For arbitrary shape `c` in the preceding zero-morphism setting, the actual coefficient
projection retains each original extracted coefficient:
\(\mathrm{shapeCoefficient}(\pi_c(\theta),i)=\mathrm{shapeCoefficient}(\theta,i)\).

Source: derived here from the original family left-inverse formula. -/
theorem shapeCoefficientProjection_retains (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) (i : ι) :
    shapeCoefficient c (shapeCoefficientProjection c θ) i = shapeCoefficient c θ i := by
  exact shapeCoefficient_mapHomologicalComplexFamily c (fun i => shapeCoefficient c θ i)
    (fun i j hij => shapeCoefficient_eq_of_edge c θ hij) i

/-- In independently universe-indexed zero-morphism categories, for zero-preserving
`F,G`, arbitrary shape `c` and an actual compatible family `a`, the coefficient projection
fixes its actual family map: \(\pi_c(A_a)=A_a:H_F\to H_G\).

Source: derived here from the original extracted-family component equation. -/
theorem shapeCoefficientProjection_family (c : ComplexShape ι)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j) :
    shapeCoefficientProjection c (mapHomologicalComplexFamily c a ha) =
      mapHomologicalComplexFamily c a ha := by
  ext K i
  change (shapeCoefficient c (mapHomologicalComplexFamily c a ha) i).app (K.X i) =
    (a i).app (K.X i)
  rw [shapeCoefficient_mapHomologicalComplexFamily]

/-- For independently universe-indexed zero-morphism categories, zero-preserving `F,G`,
any shape `c` and actual `θ`, the original coefficient projection is idempotent:
\(\pi_c(\pi_c(\theta))=\pi_c(\theta):H_F\to H_G\).
No identity assertion for arbitrary self-loop transformations is used.

Source: derived here from fixation of actual family maps. -/
theorem shapeCoefficientProjection_idempotent (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    shapeCoefficientProjection c (shapeCoefficientProjection c θ) =
      shapeCoefficientProjection c θ := by
  exact shapeCoefficientProjection_family c (fun i => shapeCoefficient c θ i)
    (fun i j hij => shapeCoefficient_eq_of_edge c θ hij)

/-- In the same independent zero-morphism setting, if `c` has no self-loop, the actual
projection recovers every original transformation: \(\pi_c(\theta)=\theta:H_F\to H_G\).
The displayed loop-free hypothesis is the actual structural condition used by full
component recovery; no desired identity is an input.

Source: derived here from original loop-free component reconstruction. -/
theorem shapeCoefficientProjection_eq_of_no_loops (c : ComplexShape ι)
    (hloop : ∀ i, ¬ c.Rel i i)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    shapeCoefficientProjection c θ = θ := by
  ext K i
  exact (shapeCoefficient_component c hloop θ K i).symm

/-- For any shape `c` in the same zero-morphism setting with zero-preserving `F`, the
actual coefficient projection preserves the original reader identity:
\(\pi_c(\mathrm{id}_{H_F})=\mathrm{id}_{H_F}\).

Source: derived here from the native identity component formula. -/
theorem shapeCoefficientProjection_id (c : ComplexShape ι) :
    shapeCoefficientProjection c (𝟙 (F.mapHomologicalComplex c)) = 𝟙 _ := by
  ext K i
  rfl

/-- In independently universe-indexed zero-morphism categories, for zero-preserving
`F,G,H`, any shape `c` and actual transformations `θ : H_F ⟶ H_G`, `ψ : H_G ⟶ H_H`,
the original coefficient parts compose:
\(\pi_c(\theta)\,;\,\pi_c(\psi)=\pi_c(\theta;\psi)\),
where a semicolon means first the left map, then the right map.

Source: derived here from actual constant-test and cochain components. -/
theorem shapeCoefficientProjection_comp (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    (ψ : G.mapHomologicalComplex c ⟶ H.mapHomologicalComplex c) :
    shapeCoefficientProjection c θ ≫ shapeCoefficientProjection c ψ =
      shapeCoefficientProjection c (θ ≫ ψ) := by
  ext K i
  rfl

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and `c,c'` be actual shapes on `ι,κ`. For a vertex map `f : ι → κ` carrying each actual
`c` edge to a `c'` edge, an actual `θ : H_F^{c'} ⟶ H_G^{c'}` has the constructed
coefficient pullback \(f^*(\theta)=A_{(a_{f(i)})}:H_F^c\to H_G^c\).
This is a coefficient-space operation, not an assumed reindexing functor on complexes.
Neither shape needs a connectedness or self-loop condition.

Source: constructed here from original coefficient extraction and actual edge preservation. -/
def pullbackShapeCoefficient (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c :=
  mapHomologicalComplexFamily c (fun i => shapeCoefficient c' θ (f i)) (by
    intro i j hij
    exact shapeCoefficient_eq_of_edge c' θ (hf i j hij))

/-- In the preceding independent zero-morphism setting with zero-preserving `F,G`, actual
shapes and actual edge-preserving `f`, the pullback has original coefficient readout:
\(\mathrm{shapeCoefficient}(f^*(\theta),i)=a_{f(i)}:F\to G\).

Source: derived here from the original family left-inverse formula. -/
theorem pullbackShapeCoefficient_retains (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') (i : ι) :
    shapeCoefficient c (pullbackShapeCoefficient c c' f hf θ) i =
      shapeCoefficient c' θ (f i) := by
  exact shapeCoefficient_mapHomologicalComplexFamily c (fun i => shapeCoefficient c' θ (f i))
    (fun i j hij => shapeCoefficient_eq_of_edge c' θ (hf i j hij)) i

/-- For any actual shape `c` and original transformation in the preceding zero-morphism
setting, pullback by the identity vertex map is precisely the actual coefficient part:
\(\mathrm{id}^*(\theta)=\pi_c(\theta)\). This is the correct identity statement even
when the shape has a self-loop.

Source: derived here from the two original component definitions. -/
theorem pullbackShapeCoefficient_id (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    pullbackShapeCoefficient c c id (fun i j hij => hij) θ = shapeCoefficientProjection c θ := by
  ext K i
  rfl

/-- In independently universe-indexed zero-morphism categories with zero-preserving
`F,G`, let actual vertex maps `f : ι → κ`, `g : κ → λ` preserve edges of the displayed
shapes `c,c',c''`. Their actual coefficient pullbacks compose strictly:
\(f^*(g^*(\theta))=(g\circ f)^*(\theta):H_F^c\to H_G^c\).
No reconstruction, complex-reindexing or desired composition equality is an input.

Source: derived here from original coefficient readout. -/
theorem pullbackShapeCoefficient_comp (c : ComplexShape ι) (c' : ComplexShape κ)
    (c'' : ComplexShape λ) (f : ι → κ) (g : κ → λ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (hg : ∀ i j, c'.Rel i j → c''.Rel (g i) (g j))
    (θ : F.mapHomologicalComplex c'' ⟶ G.mapHomologicalComplex c'') :
    pullbackShapeCoefficient c c' f hf (pullbackShapeCoefficient c' c'' g hg θ) =
      pullbackShapeCoefficient c c'' (g ∘ f) (fun i j hij => hg (f i) (f j) (hf i j hij)) θ := by
  ext K i
  change (shapeCoefficient c' (pullbackShapeCoefficient c' c'' g hg θ) (f i)).app (K.X i) =
    (shapeCoefficient c'' θ (g (f i))).app (K.X i)
  exact congrArg (fun α : F ⟶ G => α.app (K.X i))
    (pullbackShapeCoefficient_retains c' c'' g hg θ (f i))

/-- In the same independent zero-morphism setting, any actual edge-preserving vertex map
takes a native original coefficient to that same native coefficient on the target shape:
\(f^*(H_{c'}(\alpha))=H_c(\alpha):H_F^c\to H_G^c\).

Source: derived here from original constant-test and native forward component formulas. -/
theorem pullbackShapeCoefficient_native (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) (α : F ⟶ G) :
    pullbackShapeCoefficient c c' f hf (α.mapHomologicalComplex c') = α.mapHomologicalComplex c := by
  ext K i
  rfl

/-- In any category `C` with zero morphisms, for the actual singleton-loop shape and
identity reader, the constructed differential coefficient has zero original constant-test
part: \(\pi_{loop}(D)=0:H_{id}\to H_{id}\). Each constant test has zero differential.
This retains the correct projection identity without asserting `D=0`.

Source: derived here from the original constant-test and differential component definitions. -/
theorem shapeCoefficientProjection_loopDifferential {C : Type uC} [Category.{vC} C]
    [HasZeroMorphisms C] :
    shapeCoefficientProjection ComplexShape.singletonLoopCoefficientShape
      (loopDifferentialCoefficient (C := C)) = 0 := by
  ext K i
  rfl

/-- In `C = ModuleCat.{0} ℤ`, for the actual singleton-loop shape and identity reader,
the coefficient projection has a genuine nonzero element sent to zero:
\(\exists\theta:H_{id}\to H_{id},\;\theta\ne0\;\land\;\pi_{loop}(\theta)=0\).
The witness is the original differential coefficient; its actual square-zero integer
matrix test `N(x,y)=(y,0)` gives the nonzero component.

Source: derived here from the actual nilpotent integer loop control and constant tests. -/
theorem shapeCoefficientProjection_integerLoop_nonzero_killed :
    ∃ θ : (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape,
      θ ≠ 0 ∧ shapeCoefficientProjection ComplexShape.singletonLoopCoefficientShape θ = 0 := by
  exact ⟨loopDifferentialCoefficient, loopDifferentialCoefficient_integer_ne_zero,
    shapeCoefficientProjection_loopDifferential⟩

/-- For `C = ModuleCat.{0} ℤ`, the actual identity reader and singleton-loop shape,
the original coefficient projection is not injective:
\(\neg\mathrm{Injective}(\theta\mapsto\pi_{loop}(\theta))\).
Its actual nonzero differential coefficient and zero transformation have the same
constant-test coefficient part.

Source: derived here from the explicit nonzero element killed by the projection. -/
theorem shapeCoefficientProjection_integerLoop_not_injective :
    ¬ Function.Injective (fun θ :
      (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape =>
      shapeCoefficientProjection ComplexShape.singletonLoopCoefficientShape θ) := by
  intro h
  have hz : shapeCoefficientProjection ComplexShape.singletonLoopCoefficientShape
      (0 : (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape ⟶
        (𝟭 (ModuleCat.{0} ℤ)).mapHomologicalComplex ComplexShape.singletonLoopCoefficientShape) = 0 := by
    ext K i
    rfl
  exact loopDifferentialCoefficient_integer_ne_zero
    (h (shapeCoefficientProjection_loopDifferential.trans hz.symm))

/-- In independently universe-indexed zero-morphism categories with zero-preserving
`F,G`, let `c` be any shape, `θ` an actual reader transformation, and `a` an actual family
agreeing along edges. Its family map is the original coefficient part exactly when its
readout coefficients are the original ones:
\(A_a=\pi_c(\theta)\Longleftrightarrow\forall i,\;a_i=\mathrm{shapeCoefficient}(\theta,i)\).
This characterizes the compatible-family factor of the actual transformation, not the
whole transformation at a self-loop.

Source: derived here from the original left-inverse and projection-retention equations. -/
theorem shapeCoefficientProjection_characterized (c : ComplexShape ι)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j) :
    mapHomologicalComplexFamily c a ha = shapeCoefficientProjection c θ ↔
      ∀ i, a i = shapeCoefficient c θ i := by
  constructor
  · intro h i
    calc
      a i = shapeCoefficient c (mapHomologicalComplexFamily c a ha) i :=
        (shapeCoefficient_mapHomologicalComplexFamily c a ha i).symm
      _ = shapeCoefficient c (shapeCoefficientProjection c θ) i :=
        congrArg (fun η => shapeCoefficient c η i) h
      _ = shapeCoefficient c θ i := shapeCoefficientProjection_retains c θ i
  · intro h
    ext K i
    change (a i).app (K.X i) = (shapeCoefficient c θ i).app (K.X i)
    exact congrArg (fun α : F ⟶ G => α.app (K.X i)) (h i)

/-- In the same independent zero-morphism setting, any actual edge-preserving vertex map
`f` pulls the original reader identity back to the actual reader identity:
\(f^*(\mathrm{id}_{H_F^{c'}})=\mathrm{id}_{H_F^c}\).
This is the functorial identity law for coefficients, not an assertion that identity
shape pullback fixes arbitrary differential-dependent transformations.

Source: derived here from original identity and constant-test components. -/
theorem pullbackShapeCoefficient_identity (c : ComplexShape ι) (c' : ComplexShape κ) (f : ι → κ)
    (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j)) :
    pullbackShapeCoefficient c c' f hf (𝟙 (F.mapHomologicalComplex c')) =
      𝟙 (F.mapHomologicalComplex c) := by
  ext K i
  rfl

/-- For independently universe-indexed zero-morphism categories, zero-preserving `F,G,H`,
actual shapes `c,c'`, an actual edge-preserving `f`, and original transformations
`θ : H_F^{c'} ⟶ H_G^{c'}`, `ψ : H_G^{c'} ⟶ H_H^{c'}`, coefficient pullback preserves
their actual composition: \(f^*(\theta;\psi)=f^*(\theta);f^*(\psi)\).
A semicolon means first the left map, then the right map.

Source: derived here from actual constant-test and native composition components. -/
theorem pullbackShapeCoefficient_composition (c : ComplexShape ι) (c' : ComplexShape κ)
    (f : ι → κ) (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c')
    (ψ : G.mapHomologicalComplex c' ⟶ H.mapHomologicalComplex c') :
    pullbackShapeCoefficient c c' f hf (θ ≫ ψ) =
      pullbackShapeCoefficient c c' f hf θ ≫ pullbackShapeCoefficient c c' f hf ψ := by
  ext K i
  rfl

/-- In the same independent zero-morphism setting with zero-preserving `F,G`, any actual
edge-preserving `f` gives a pullback lying in the compatible-family part:
\(\pi_c(f^*(\theta))=f^*(\theta):H_F^c\to H_G^c\).
No loop exclusion or expected projection equality is an input.

Source: derived here from fixation of actual family maps. -/
theorem pullbackShapeCoefficient_target_projection (c : ComplexShape ι) (c' : ComplexShape κ)
    (f : ι → κ) (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    shapeCoefficientProjection c (pullbackShapeCoefficient c c' f hf θ) =
      pullbackShapeCoefficient c c' f hf θ := by
  exact shapeCoefficientProjection_family c (fun i => shapeCoefficient c' θ (f i))
    (fun i j hij => shapeCoefficient_eq_of_edge c' θ (hf i j hij))

/-- For the same actual edge-preserving `f`, coefficient pullback depends only on the
original compatible-family part of the source transformation:
\(f^*(\pi_{c'}(\theta))=f^*(\theta):H_F^c\to H_G^c\).
This equality uses retention of the original coefficients, rather than an identity
assumption for a self-loop transformation.

Source: derived here from original projection retention. -/
theorem pullbackShapeCoefficient_source_projection (c : ComplexShape ι) (c' : ComplexShape κ)
    (f : ι → κ) (hf : ∀ i j, c.Rel i j → c'.Rel (f i) (f j))
    (θ : F.mapHomologicalComplex c' ⟶ G.mapHomologicalComplex c') :
    pullbackShapeCoefficient c c' f hf (shapeCoefficientProjection c' θ) =
      pullbackShapeCoefficient c c' f hf θ := by
  ext K i
  change (shapeCoefficient c' (shapeCoefficientProjection c' θ) (f i)).app (K.X i) =
    (shapeCoefficient c' θ (f i)).app (K.X i)
  exact congrArg (fun α : F ⟶ G => α.app (K.X i))
    (shapeCoefficientProjection_retains c' θ (f i))

end CategoryTheory.NatTrans
