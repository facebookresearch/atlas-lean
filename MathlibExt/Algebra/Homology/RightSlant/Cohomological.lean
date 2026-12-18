/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RightSlant.Cocycles
import Mathlib.Tactic

/-!
# Cohomological slant on the tensor product
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped MonoidalCategory TensorProduct
namespace ChainComplex.RightSlant
universe u
variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

private lemma kills (i j : ℕ) : coprod.desc
    ((cochains (tensorObj K L)).toCycles ((ComplexShape.up ℕ).prev (i + j)) (i + j) ▷ L.cycles j)
    ((cochains (tensorObj K L)).cycles (i + j) ◁ L.toCycles (j + 1) j) ≫
    (cocycleSlice K L i j ≫ (cochains K).homologyπ i) = 0 := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc_assoc, comp_zero]; apply ModuleCat.MonoidalCategory.tensor_ext
    intro b y; exact coboundary_left K L i j _ b y
  · rw [coprod.inr_desc_assoc, comp_zero]; apply ModuleCat.MonoidalCategory.tensor_ext
    intro b y; exact boundary_right K L i j b y

/-- **Product cohomology slants against right-factor homology.**
For nonnegative chain complexes $K,L$ over a commutative ring, pair a degree-$(i+j)$
cohomology class on $K\otimes L$ with a degree-$j$ homology class of $L$ to obtain a
cohomology class in degree $i$ on $K$. A coboundary in the first input and a boundary in the
second both give zero in the output. No Künneth splitting or finite-type assumption is needed.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for product cells. The descent for general module complexes
is derived here. -/
def cohomological (i j : ℕ) : (cochains (tensorObj K L)).homology (i + j) ⊗ L.homology j ⟶
    (cochains K).homology i :=
  tensorHomologyDesc _ _ _ rfl _ (j + 1) _ (ChainComplex.prev ..) _ (kills K L i j)

lemma cohomological_read (i j : ℕ) (b : (cochains (tensorObj K L)).cycles (i + j))
    (y : L.cycles j) :
    cohomological K L i j (((cochains _).homologyπ _ b) ⊗ₜ[R] (L.homologyπ j y)) =
      (cochains K).homologyπ i (cocycleSlice K L i j (b ⊗ₜ[R] y)) :=
  ConcreteCategory.congr_hom (tensor_homologyπ_comp_tensorHomologyDesc _ _ _ rfl _ (j + 1) _
    (ChainComplex.prev ..) _ (kills K L i j)) (b ⊗ₜ[R] y)

end ChainComplex.RightSlant
