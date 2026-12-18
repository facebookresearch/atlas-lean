/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.ShapeCoefficientClassification
public import Mathlib.Logic.Relation

/-!
# Coefficient reconstruction along actual shape zigzags

Compatible coefficients transport along the native equivalence closure of shape edges.
For a loop-free connected shape with an actual chosen index, the original native forward
coefficient map is bijective, and the inverse coefficient is independent of that index.
A chosen index alone already makes the native coefficient map injective.

No zero object, product, expected equivalence or original-functor fullness is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uI uC vC uD vD

namespace CategoryTheory.NatTrans

variable {ι : Type uI} {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
`c` be any shape on `ι`, and `a i : F ⟶ G` agree along every edge. An actual native
zigzag `Relation.EqvGen c.Rel i j` transports the original coefficient:
\(a_i=a_j:F\to G\). This uses the native edge/reflexive/symmetric/transitive constructors.

Source: derived here by native equivalence-closure induction. -/
theorem mapHomologicalComplexFamily_eq_of_zigzag (c : ComplexShape ι)
    (a : ι → (F ⟶ G)) (ha : ∀ i j, c.Rel i j → a i = a j)
    {i j : ι} (h : Relation.EqvGen c.Rel i j) : a i = a j := by
  induction h with
  | rel p q hpq => exact ha p q hpq
  | refl => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ hpq hqr => exact hpq.trans hqr

/-- In independently universe-indexed categories `C,D` with zero morphisms, for functors
`F,G` preserving zero, an actual `θ : H_F ⟶ H_G` and a shape `c` without self-loops,
the reconstructed coefficients transport along any supplied native shape zigzag:
\(\mathrm{EqvGen}(c.\mathrm{Rel},i,j)\Rightarrow a_i=a_j\).
The coefficients are constructed from original constant tests, rather than given as a family.

Source: derived here from actual identity-edge agreement and native zigzag induction. -/
theorem shapeCoefficient_eq_of_zigzag (c : ComplexShape ι) (hloop : ∀ i, ¬ c.Rel i i)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    {i j : ι} (h : Relation.EqvGen c.Rel i j) :
    shapeCoefficient c θ i = shapeCoefficient c θ j := by
  apply mapHomologicalComplexFamily_eq_of_zigzag c (fun i => shapeCoefficient c θ i) _ h
  intro p q hpq
  apply shapeCoefficient_eq_of_nonloop_edge c θ p q hpq
  intro heq
  subst q
  exact (hloop p) hpq

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and `c` be an arbitrary shape with an actual index `i₀`. The existing native coefficient
extension is injective: \(H(\alpha)=H(\beta)\Rightarrow\alpha=\beta\).
The constant complex with all terms `X` reads its original coefficient at `i₀`.
No connectedness or self-loop exclusion is required for this injectivity result.

Source: derived here from actual constant-test components. -/
theorem mapHomologicalComplex_injective_of_index (c : ComplexShape ι) (i₀ : ι) :
    Function.Injective (fun α : F ⟶ G => α.mapHomologicalComplex c) := by
  intro α β h
  ext X
  let K := constantZeroDifferential c X
  exact congrArg
    (fun θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c => (θ.app K).f i₀) h

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
`c` have no self-loop, and let `i₀ : ι` be an actual chosen degree. Suppose every two
degrees are joined by a supplied native zigzag. For an actual `θ : H_F ⟶ H_G`, its
single original coefficient retains every component:
\((\theta_K)^i=(a_{i_0})_{K^i}:F(K^i)\to G(K^i)\).
The coefficient is constructed from the constant test at `i₀`; connectedness transports
the actual degree coefficient to that chosen index.

Source: derived here from full component recovery and actual shape zigzags. -/
theorem connectedShapeCoefficient_component (c : ComplexShape ι)
    (hloop : ∀ i, ¬ c.Rel i i) (i₀ : ι)
    (hconn : ∀ i j, Relation.EqvGen c.Rel i j)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c)
    (K : HomologicalComplex C c) (i : ι) :
    (θ.app K).f i = (shapeCoefficient c θ i₀).app (K.X i) := by
  calc
    (θ.app K).f i = (shapeCoefficient c θ i).app (K.X i) :=
      shapeCoefficient_component c hloop θ K i
    _ = (shapeCoefficient c θ i₀).app (K.X i) :=
      congrArg (fun α : F ⟶ G => α.app (K.X i))
        (shapeCoefficient_eq_of_zigzag c hloop θ (hconn i i₀))

/-- For independently universe-indexed categories `C,D` with zero morphisms, functors
`F,G` preserving zero, and an actual shape `c` that is loop-free and zigzag connected
with a chosen index `i₀`, the native coefficient extension is a true equivalence:
\(\mathrm{Nat}(F,G)\cong\mathrm{Nat}(H_F,H_G)\).
Its inverse is the original constant-test coefficient at `i₀`; both inverse laws are
proved from actual component recovery. No fullness or reconstructed coefficient is an input.

Source: constructed here from native forward coefficients and actual shape reconstruction. -/
def mapHomologicalComplexConnectedEquiv (c : ComplexShape ι)
    (hloop : ∀ i, ¬ c.Rel i i) (i₀ : ι)
    (hconn : ∀ i j, Relation.EqvGen c.Rel i j) :
    (F ⟶ G) ≃ (F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) where
  toFun α := α.mapHomologicalComplex c
  invFun θ := shapeCoefficient c θ i₀
  left_inv α := by ext X; rfl
  right_inv θ := by
    ext K i
    exact (connectedShapeCoefficient_component c hloop i₀ hconn θ K i).symm

/-- In the preceding independently universe-indexed zero-morphism setting with `F,G`
preserving zero, a loop-free zigzag-connected shape `c`, and two actual chosen indices
`i₀,i₁`, the two inverse coefficient readouts agree:
\(E_{i_0}^{-1}(\theta)=E_{i_1}^{-1}(\theta):F\to G\).
Both values use the original actual transformation `θ`; no comparison equality is assumed.

Source: derived here from original coefficient transport along the supplied zigzag. -/
theorem mapHomologicalComplexConnectedEquiv_inverse_independent (c : ComplexShape ι)
    (hloop : ∀ i, ¬ c.Rel i i) (i₀ i₁ : ι)
    (hconn : ∀ i j, Relation.EqvGen c.Rel i j)
    (θ : F.mapHomologicalComplex c ⟶ G.mapHomologicalComplex c) :
    (mapHomologicalComplexConnectedEquiv c hloop i₀ hconn).symm θ =
      (mapHomologicalComplexConnectedEquiv c hloop i₁ hconn).symm θ := by
  exact shapeCoefficient_eq_of_zigzag c hloop θ (hconn i₀ i₁)

end CategoryTheory.NatTrans
