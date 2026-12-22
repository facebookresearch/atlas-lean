/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Arrow
public import MathlibExt.CategoryTheory.FunctorFamily.ArrowFailureDegree

/-!
# Natural coefficient maps as complete arrow diagrams

Let \(F,G:C\to D\) be functors and \(\alpha:F\Rightarrow G\) a natural
transformation. Its arrow diagram sends \(X\) to \(F(X)\xrightarrow{\alpha_X}G(X)\)
and sends \(f:X\to Y\) to the commutative square with sides \(F(f),G(f)\).
Naturality gives the square in the covariant direction of the given category \(C\).
All original maps, identities and compositions are retained.

For natural-transformation families, the standalone arrow failure support,
uniform bounds and exact degrees therefore have their literal componentwise
interpretations. This construction does not depend on an ordinary-prototype
module or add additive, abelian or zero-object assumptions.

Source: derived here.
-/

@[expose] public noncomputable section

universe uC vC uD vD

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {F G : C ⥤ D}

/-- **The complete diagram of a natural coefficient map.** Let \(C,D\) be
categories, \(F,G:C\to D\) functors, and \(\alpha:F\Rightarrow G\) natural.
The associated functor \(C\to\operatorname{Arr}(D)\) has arrows \(\alpha_X\)
and squares \((F(f),G(f))\). Its commutativity is exactly the original naturality
identity \(\alpha_Y\circ F(f)=G(f)\circ\alpha_X\).

Source: derived here. -/
def coefficientArrowDiagram (α : F ⟶ G) : C ⥤ Arrow D where
  obj X := Arrow.mk (α.app X)
  map f := Arrow.homMk (F.map f) (G.map f) (α.naturality f)
  map_id X := by
    apply Arrow.hom_ext _ _
    · change F.map (𝟙 X) = 𝟙 (F.obj X)
      exact F.map_id X
    · change G.map (𝟙 X) = 𝟙 (G.obj X)
      exact G.map_id X
  map_comp f g := by
    apply Arrow.hom_ext _ _
    · change F.map (f ≫ g) = F.map f ≫ F.map g
      exact F.map_comp f g
    · change G.map (f ≫ g) = G.map f ≫ G.map g
      exact G.map_comp f g






section Families

variable {Φ Ψ : ℕ → (C ⥤ D)}


/-- **A component witness at an actual degree.** For natural-transformation
families \(\alpha_n:\Phi_n\Rightarrow\Psi_n\) between functors \(C\to D\),
an index is in the arrow failure support exactly when some original component
at that degree fails the given morphism property \(P\).

Source: derived here. -/
theorem mem_coefficientArrowDiagram_failureSupport_iff (P : MorphismProperty D)
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (n : ℕ) :
    n ∈ FunctorFamily.arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram) ↔
      ∃ X : C, ¬ P ((α n).app X) :=
  Iff.rfl

/-- **No failure at a degree means every original component has the property.**
Let \(\alpha_n:\Phi_n\Rightarrow\Psi_n\) be natural between functors \(C\to D\).
For any morphism property \(P\), absence from the arrow failure support at \(n\)
is equivalent to \(P(\alpha_{n,X})\) for every \(X\in C\).

Source: derived here. -/
theorem not_mem_coefficientArrowDiagram_failureSupport_iff (P : MorphismProperty D)
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (n : ℕ) :
    n ∉ FunctorFamily.arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram) ↔
      ∀ X : C, P ((α n).app X) :=
  FunctorFamily.not_mem_arrowFailureSupport_iff P
    (fun n => (α n).coefficientArrowDiagram) n

/-- **Empty failure support for natural coefficient families.** Let
\(\alpha_n:\Phi_n\Rightarrow\Psi_n\) be natural between functors \(C\to D\),
and let \(P\) be a morphism property. Their arrow failure support is empty
exactly when all original components at all degrees have \(P\).

Source: derived here. -/
theorem coefficientArrowDiagram_failureSupport_eq_empty_iff (P : MorphismProperty D)
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) :
    FunctorFamily.arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram) = ∅ ↔
      ∀ n : ℕ, ∀ X : C, P ((α n).app X) :=
  FunctorFamily.arrowFailureSupport_eq_empty_iff P
    (fun n => (α n).coefficientArrowDiagram)

/-- **Uniform bounds on the original coefficient maps.** For natural families
\(\alpha_n:\Phi_n\Rightarrow\Psi_n\) between functors \(C\to D\), a uniform
arrow-diagram \(P\)-bound at \(d\) means exactly that every original component
with \(n>d\) has \(P\). No additive or exactness assumption is needed.

Source: derived here. -/
theorem coefficientArrowDiagram_holdsAbove_iff (P : MorphismProperty D)
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (d : ℕ) :
    FunctorFamily.ArrowFailure.HoldsAbove P
      (fun n => (α n).coefficientArrowDiagram) d ↔
      ∀ n : ℕ, d < n → ∀ X : C, P ((α n).app X) :=
  Iff.rfl

/-- **An exact failure degree retains the original component witness.** Let
\(\alpha_n:\Phi_n\Rightarrow\Psi_n\) be natural between functors \(C\to D\),
and let \(P\) be a morphism property. Exact arrow failure degree \(d\) means
all original components beyond \(d\) have \(P\), and some original component
\(\alpha_{d,X}\) fails \(P\). Empty source categories supply no boundary witness.

Source: derived here. -/
theorem coefficientArrowDiagram_hasDimension_iff (P : MorphismProperty D)
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (d : ℕ) :
    FunctorFamily.ArrowFailure.HasDimension P
      (fun n => (α n).coefficientArrowDiagram) d ↔
      (∀ n : ℕ, d < n → ∀ X : C, P ((α n).app X)) ∧
        ∃ X : C, ¬ P ((α d).app X) :=
  Iff.rfl


/-- **Failure support under compatible natural coefficient isomorphisms.** Let
\(\alpha_n:\Phi_n\Rightarrow\Psi_n\) and
\(\beta_n:\Phi'_n\Rightarrow\Psi'_n\) be natural between functors \(C\to D\).
Suppose natural isomorphisms \(e_{F,n}:\Phi_n\cong\Phi'_n\) and
\(e_{G,n}:\Psi_n\cong\Psi'_n\) satisfy
\(e_{G,n}\circ\alpha_n=\beta_n\circ e_{F,n}\). For an arrow-isomorphism-invariant
property \(P\), the two complete coefficient diagrams have equal failure support.
The given coefficient square supplies the actual arrow isomorphism.

Source: derived here. -/
theorem coefficientArrowDiagram_failureSupport_natIso
    {Φ' Ψ' : ℕ → (C ⥤ D)} (P : MorphismProperty D) [P.RespectsIso]
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (β : ∀ n : ℕ, Φ' n ⟶ Ψ' n)
    (eF : ∀ n : ℕ, Φ n ≅ Φ' n) (eG : ∀ n : ℕ, Ψ n ≅ Ψ' n)
    (h : ∀ n : ℕ, α n ≫ (eG n).hom = (eF n).hom ≫ β n) :
    FunctorFamily.arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram) =
      FunctorFamily.arrowFailureSupport P (fun n => (β n).coefficientArrowDiagram) := by
  apply FunctorFamily.arrowFailureSupport_congr_iso P
    (fun n => (α n).coefficientArrowDiagram) (fun n => (β n).coefficientArrowDiagram)
  intro n X
  exact Arrow.isoMk ((eF n).app X) ((eG n).app X) (NatTrans.congr_app (h n) X).symm

/-- **Uniform bounds under compatible natural coefficient isomorphisms.** Let
\(\alpha_n:\Phi_n\Rightarrow\Psi_n\) and
\(\beta_n:\Phi'_n\Rightarrow\Psi'_n\) be natural between functors \(C\to D\).
Suppose endpoint natural isomorphisms satisfy
\(e_{G,n}\circ\alpha_n=\beta_n\circ e_{F,n}\). For an arrow-isomorphism-invariant
property \(P\), the original component families have the same uniform bound
at every degree \(d\); every naturality square is retained by the diagrams.

Source: derived here. -/
theorem coefficientArrowDiagram_holdsAbove_natIso_iff
    {Φ' Ψ' : ℕ → (C ⥤ D)} (P : MorphismProperty D) [P.RespectsIso]
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (β : ∀ n : ℕ, Φ' n ⟶ Ψ' n)
    (eF : ∀ n : ℕ, Φ n ≅ Φ' n) (eG : ∀ n : ℕ, Ψ n ≅ Ψ' n)
    (h : ∀ n : ℕ, α n ≫ (eG n).hom = (eF n).hom ≫ β n) (d : ℕ) :
    FunctorFamily.ArrowFailure.HoldsAbove P
      (fun n => (α n).coefficientArrowDiagram) d ↔
      FunctorFamily.ArrowFailure.HoldsAbove P
        (fun n => (β n).coefficientArrowDiagram) d := by
  rw [FunctorFamily.ArrowFailure.holdsAbove_iff_forall_le,
    FunctorFamily.ArrowFailure.holdsAbove_iff_forall_le,
    coefficientArrowDiagram_failureSupport_natIso P α β eF eG h]

/-- **Exact degrees under compatible natural coefficient isomorphisms.** Let
\(\alpha_n:\Phi_n\Rightarrow\Psi_n\) and
\(\beta_n:\Phi'_n\Rightarrow\Psi'_n\) be natural between functors \(C\to D\),
with endpoint natural isomorphisms satisfying
\(e_{G,n}\circ\alpha_n=\beta_n\circ e_{F,n}\). For an arrow-isomorphism-invariant
property \(P\), exact failure degrees agree, including the original boundary
component witnesses and all uniform higher-degree bounds.

Source: derived here. -/
theorem coefficientArrowDiagram_hasDimension_natIso_iff
    {Φ' Ψ' : ℕ → (C ⥤ D)} (P : MorphismProperty D) [P.RespectsIso]
    (α : ∀ n : ℕ, Φ n ⟶ Ψ n) (β : ∀ n : ℕ, Φ' n ⟶ Ψ' n)
    (eF : ∀ n : ℕ, Φ n ≅ Φ' n) (eG : ∀ n : ℕ, Ψ n ≅ Ψ' n)
    (h : ∀ n : ℕ, α n ≫ (eG n).hom = (eF n).hom ≫ β n) (d : ℕ) :
    FunctorFamily.ArrowFailure.HasDimension P
      (fun n => (α n).coefficientArrowDiagram) d ↔
      FunctorFamily.ArrowFailure.HasDimension P
        (fun n => (β n).coefficientArrowDiagram) d := by
  change (FunctorFamily.ArrowFailure.HoldsAbove P
      (fun n => (α n).coefficientArrowDiagram) d ∧
      d ∈ FunctorFamily.arrowFailureSupport P (fun n => (α n).coefficientArrowDiagram)) ↔
    (FunctorFamily.ArrowFailure.HoldsAbove P
      (fun n => (β n).coefficientArrowDiagram) d ∧
      d ∈ FunctorFamily.arrowFailureSupport P (fun n => (β n).coefficientArrowDiagram))
  rw [coefficientArrowDiagram_holdsAbove_natIso_iff P α β eF eG h d,
    coefficientArrowDiagram_failureSupport_natIso P α β eF eG h]

end Families

end CategoryTheory.NatTrans
