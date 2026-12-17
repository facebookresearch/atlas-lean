/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomCochains
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
**Adjunction on genuine Hom cocycles and outgoing differential images.**

For an additive adjunction $F\dashv G$, integer complexes $K$ in $C$ and
$L$ in $D$, the termwise Hom adjunction commutes with the original signed
Hom differential. It therefore restricts to the actual subgroup of degree-$n$
cocycles and identifies the actual image of the preceding differential.

The target complex $L$ may have arbitrarily many nonzero terms. The
right-adjoint additive structure is earned from the adjunction. No exactness,
support bound or preservation of products in either source category is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **The Hom adjunction identifies the actual cocycle subgroups.**

For every integer degree $n$, the coefficientwise adjunction identifies
the subgroup $Z^n\operatorname{Hom}(F(K),L)$ with
$Z^n\operatorname{Hom}(K,G(L))$. The subgroup is the kernel of the native
signed Hom differential, and both directions use its proven commutation.

Source: derived here.
-/
def adjunctionHomCocycleAddEquiv (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) n := by
  letI : G.Additive := adj.right_adjoint_additive
  exact
    { toFun := fun z => Cocycle.mk (adjunctionHomCochainAddEquiv adj K L n z.1) (n + 1) rfl (by
        rw [← adjunctionHomCochainAddEquiv_δ, Cocycle.δ_eq_zero, map_zero])
      invFun := fun z => Cocycle.mk ((adjunctionHomCochainAddEquiv adj K L n).symm z.1) (n + 1) rfl (by
        rw [← adjunctionHomCochainAddEquiv_symm_δ, Cocycle.δ_eq_zero, map_zero])
      left_inv := fun z => by
        apply Subtype.ext
        exact (adjunctionHomCochainAddEquiv adj K L n).symm_apply_apply z.1
      right_inv := fun z => by
        apply Subtype.ext
        exact (adjunctionHomCochainAddEquiv adj K L n).apply_symm_apply z.1
      map_add' := fun z z' => by
        apply Subtype.ext
        exact (adjunctionHomCochainAddEquiv adj K L n).map_add z.1 z'.1 }

/-- **Underlying cochain of the adjoint cocycle.**

For a native degree-$n$ cocycle $z:F(K)\to L$, the underlying cochain
of its adjoint cocycle is the coefficientwise Hom adjunction of $z$.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_coe (n : ℤ)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    (adjunctionHomCocycleAddEquiv adj K L n z).1 = adjunctionHomCochainAddEquiv adj K L n z.1 := rfl

/-- **Underlying cochain of the inverse adjoint cocycle.**

For a native degree-$n$ cocycle $z:K\to G(L)$, the inverse adjoint
cocycle has the inverse coefficientwise Hom adjunction as its underlying cochain.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_symm_coe (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ z : Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) n,
      ((adjunctionHomCocycleAddEquiv adj K L n).symm z).1 =
        (adjunctionHomCochainAddEquiv adj K L n).symm z.1 := by
  letI : G.Additive := adj.right_adjoint_additive
  intro z
  rfl

/-- **The actual outgoing differential image is preserved and reflected.**

For $z\in Z^n\operatorname{Hom}(F(K),L)$, the adjoint cocycle belongs
to the image $B^n\operatorname{Hom}(K,G(L))$ if and only if $z$ belongs
to $B^n\operatorname{Hom}(F(K),L)$. Each image witness is transported by
the actual inverse or forward cochain adjunction, retaining the preceding degree.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_mem_coboundaries_iff (n : ℤ)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G.Additive := adj.right_adjoint_additive
    adjunctionHomCocycleAddEquiv adj K L n z ∈
        coboundaries K ((G.mapHomologicalComplex (.up ℤ)).obj L) n ↔
      z ∈ coboundaries ((F.mapHomologicalComplex (.up ℤ)).obj K) L n := by
  letI : G.Additive := adj.right_adjoint_additive
  constructor
  · rintro ⟨m, hm, w, hw⟩
    refine ⟨m, hm, (adjunctionHomCochainAddEquiv adj K L m).symm w, ?_⟩
    calc
      δ m n ((adjunctionHomCochainAddEquiv adj K L m).symm w) =
          (adjunctionHomCochainAddEquiv adj K L n).symm (δ m n w) :=
        (adjunctionHomCochainAddEquiv_symm_δ adj K L m n w).symm
      _ = z.1 := by
        rw [hw, adjunctionHomCocycleAddEquiv_coe, AddEquiv.symm_apply_apply]
  · rintro ⟨m, hm, w, hw⟩
    refine ⟨m, hm, adjunctionHomCochainAddEquiv adj K L m w, ?_⟩
    rw [← adjunctionHomCochainAddEquiv_δ, hw, adjunctionHomCocycleAddEquiv_coe]

/-- **The Hom adjunction maps the full boundary subgroup onto the target one.**

For every integer degree $n$, the image of
$B^n\operatorname{Hom}(F(K),L)$ under the actual cocycle adjunction is
exactly $B^n\operatorname{Hom}(K,G(L))$. This is the subgroup equality
used by the native quotient-congruence construction.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_coboundaries_map (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    (coboundaries ((F.mapHomologicalComplex (.up ℤ)).obj K) L n).map
        (adjunctionHomCocycleAddEquiv adj K L n).toAddMonoidHom =
      coboundaries K ((G.mapHomologicalComplex (.up ℤ)).obj L) n := by
  letI : G.Additive := adj.right_adjoint_additive
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (adjunctionHomCocycleAddEquiv_mem_coboundaries_iff adj K L n w).2 hw
  · intro hz
    refine ⟨(adjunctionHomCocycleAddEquiv adj K L n).symm z, ?_,
      (adjunctionHomCocycleAddEquiv adj K L n).apply_symm_apply z⟩
    apply (adjunctionHomCocycleAddEquiv_mem_coboundaries_iff adj K L n _).1
    simpa only [AddEquiv.apply_symm_apply] using hz

end CochainComplex.HomComplex
