/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Degreewise
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexPairing

/-!
# Filtered degreewise DG pairings

An integer-cochain DG pairing preserves three increasing filtrations when
its component on pieces at cuts `a,b` vanishes in the output quotient by
cut `a+b`. The tensor summand equations prove this condition for the
assembled cochain map. Conversely, a filtration-preserving tensor map
restricts to precisely these component equations.

For monomorphic output inclusions, the existing finite-cut multiplication
is its unique cochain lift. If the input supplies DG pairings on the
finite pieces, that lift is the assembly of the supplied pairing. This
identifies the two constructions by the output inclusion, rather than
assuming an interval or page product.

Tensor complexes are required only for the two total inputs and the
specified pairs of finite pieces. Descent to interval cohomology uses
left and right tensor preservation of coequalizers. The cochain sign in
every connecting-map law comes from the degreewise Leibniz equation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]

/-- A filtered DG pairing is given at the level of cochain components.
The quotient equation says that `F_a · G_b` lies in `H_(a+b)`. -/
structure Filtered (F G H : EInt ⥤ CochainComplex C ℤ) where
  total : Degreewise (F.obj ⊤) (G.obj ⊤) (H.obj ⊤)
  filtration : ∀ a b n m : ℤ,
    ((F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))).f n ⊗ₘ
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f m) ≫
        total.pair n m ≫
          (cokernel.π (H.map
            (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)))).f (n + m) = 0

namespace Filtered

variable {F G H : EInt ⥤ CochainComplex C ℤ} (D : Filtered F G H)

/-- Transporting the output degree leaves the same filtration quotient equation. -/
theorem filtrationAt (a b n m k : ℤ) (hnm : n + m = k) :
    ((F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top))).f n ⊗ₘ
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))).f m) ≫
        D.total.pairAt n m k hnm ≫
          (cokernel.π (H.map
            (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)))).f k = 0 := by
  subst k
  simpa only [Degreewise.pairAt_sum] using D.filtration a b n m

/-- Supplied DG maps on the finite pieces imply the component filtration condition.
Compatibility is an equation of the supplied cochain-component maps. -/
def ofFinitePairings
    (P : Degreewise (F.obj ⊤) (G.obj ⊤) (H.obj ⊤))
    (S : ∀ a b : ℤ, Degreewise (F.obj (a : EInt)) (G.obj (b : EInt))
      (H.obj ((a + b : ℤ) : EInt)))
    (hS : ∀ a b : ℤ, (S a b).Compatible P
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)))
      (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)))) :
    Filtered F G H where
  total := P
  filtration a b n m := by
    rw [← Category.assoc, hS a b n m, Category.assoc]
    have hπ := HomologicalComplex.congr_hom
      (cokernel.condition (H.map
        (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)))) (n + m)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hπ
    rw [hπ, comp_zero]

section TensorMaps

variable [HomologicalComplex.HasTensor (F.obj ⊤) (G.obj ⊤)]
  [∀ a b : ℤ, HomologicalComplex.HasTensor (F.obj (a : EInt)) (G.obj (b : EInt))]

/-- The total cochain map assembled from the filtered DG components. -/
abbrev toTensorMap : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤ :=
  D.total.toTensorMap

/-- Component filtration equations imply preservation by the assembled cochain map.
The proof tests every diagonal coproduct inclusion. -/
theorem preservesFiltration : MultiplicationPreservesFiltration F G H D.toTensorMap := by
  intro a b
  apply HomologicalComplex.hom_ext
  intro k
  simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro n m hnm
  rw [← Category.assoc, ι_tensorHom_f, Category.assoc,
    D.total.ι_toTensorMap_f_assoc, comp_zero]
  exact D.filtrationAt a b n m k hnm

/-- Restrict an actual filtered tensor cochain map to its DG component equations. -/
def ofTensorMap
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) : Filtered F G H where
  total := DGCochainPairing.ofTensorMap μ
  filtration a b n m := by
    have hc := HomologicalComplex.congr_hom (hμ a b) (n + m)
    have hs := congrArg (fun t => HomologicalComplex.ιTensorObj
      (F.obj (a : EInt)) (G.obj (b : EInt)) n m (n + m) rfl ≫ t) hc
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
      Category.assoc, comp_zero] at hs
    rw [← Category.assoc, ι_tensorHom_f, Category.assoc] at hs
    exact hs

/-- The restricted filtered pairing assembles to the same supplied cochain map. -/
@[simp]
theorem ofTensorMap_toTensorMap
    (μ : HomologicalComplex.tensorObj (F.obj ⊤) (G.obj ⊤) ⟶ H.obj ⊤)
    (hμ : MultiplicationPreservesFiltration F G H μ) :
    (ofTensorMap μ hμ).toTensorMap = μ :=
  DGCochainPairing.toTensorMap_ofTensorMap μ

/-- Existing finite-cut multiplication applied to the assembled DG pairing. -/
abbrev finitePair
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) (a b : ℤ) :
    HomologicalComplex.tensorObj (F.obj (a : EInt)) (G.obj (b : EInt)) ⟶
      H.obj ((a + b : ℤ) : EInt) :=
  finiteMultiply F G H hH D.toTensorMap D.preservesFiltration a b

/-- The finite product recovers the original total product under the output inclusion. -/
@[reassoc]
theorem finitePair_inclusion
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) (a b : ℤ) :
    D.finitePair hH a b ≫
        H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)) =
      HomologicalComplex.tensorHom
        (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
        (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top))) ≫ D.toTensorMap :=
  finiteMultiply_comp F G H hH D.toTensorMap D.preservesFiltration a b

/-- A supplied finite-piece DG pairing agrees with the unique constructed finite lift. -/
theorem finitePair_eq_assembly
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) (a b : ℤ)
    (S : Degreewise (F.obj (a : EInt)) (G.obj (b : EInt))
      (H.obj ((a + b : ℤ) : EInt)))
    (hS : S.Compatible D.total
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)))
      (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top)))) :
    D.finitePair hH a b = S.toTensorMap := by
  let t := H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))
  letI : Mono t := hH _
  apply (cancel_mono t).1
  exact (D.finitePair_inclusion hH a b).trans hS.tensorMap

/-- Component formula for the constructed finite lift when finite DG data is supplied. -/
@[reassoc]
theorem finitePair_component
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) (a b : ℤ)
    (S : Degreewise (F.obj (a : EInt)) (G.obj (b : EInt))
      (H.obj ((a + b : ℤ) : EInt)))
    (hS : S.Compatible D.total
      (F.map (homOfLE (show (a : EInt) ≤ ⊤ from le_top)))
      (G.map (homOfLE (show (b : EInt) ≤ ⊤ from le_top)))
      (H.map (homOfLE (show ((a + b : ℤ) : EInt) ≤ ⊤ from le_top))))
    (n m k : ℤ) (hnm : n + m = k) :
    HomologicalComplex.ιTensorObj (F.obj (a : EInt)) (G.obj (b : EInt)) n m k hnm ≫
        (D.finitePair hH a b).f k = S.pairAt n m k hnm := by
  rw [D.finitePair_eq_assembly hH a b S hS, S.ι_toTensorMap_f]

section IntervalDescent

variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

/-- The interval pairing is obtained by the existing quotient/cycle/homology descent. -/
abbrev intervalPairing
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f)) :
    IntervalPairing (ofMonicComplexDiagram F hF)
      (ofMonicComplexDiagram G hG) (ofMonicComplexDiagram H hH) :=
  intervalPairingOfFilteredMultiplication F G H hF hG hH
    D.toTensorMap D.preservesFiltration

/-- The interval product is the descended cochain product, at the stated degree and cuts. -/
@[simp]
theorem intervalPairing_pair
    (hF : ∀ {i j : EInt} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : EInt} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : EInt} (f : i ⟶ j), Mono (H.map f))
    (n m k a b c d s t : ℤ) (hnm : n + m = k)
    (hab : a ≤ b) (hcd : c ≤ d) (hst : s ≤ t)
    (hleft : a + d ≤ s) (hright : b + c ≤ s) (hupper : b + d ≤ t) :
    (D.intervalPairing hF hG hH).pair n m k a b c d s t hnm
      hab hcd hst hleft hright hupper =
    intervalHomologyProduct F G H hH D.toTensorMap D.preservesFiltration
      a b c d s t hab hcd hst hleft hright hupper n m k hnm := rfl

end IntervalDescent
end TensorMaps
end Filtered
end HomologicalComplex.DGCochainPairing
