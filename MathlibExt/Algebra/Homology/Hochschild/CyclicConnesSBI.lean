/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientComparison

/-!
# Canonical SBI maps on the actual alternating coefficient model

The actual chain homotopy comparison identifies ordinary alternating cyclic
homology with the canonical coefficient Connes homology. It supplies the SBI
diagram on the original alternating homology objects. Exactness and all three
map squares come from the native Connes presentation through the computed
comparison. Neither ground coefficient flatness nor an output isomorphism is
an assumption.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w z

namespace ModuleCat.Algebra.Hochschild.CyclicConnes

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]
  (M : ModuleCat.{max u w} k)
local notation "E" => ModuleCat.{max u v w z} k
local notation "K" => coefficientRegularMixed.{u, v, w, z} k A M
local notation "D" => (((MixedComplex.coefficientSBIFunctor k).obj M).obj
  (liftedRegularMixed.{u, v, z} k A))

/-- The SBI diagram has ordinary homology of the actual coefficient regular
complex and cyclic homology of the actual alternating coefficient tensor model. -/
def ordinarySBIDiagram : NatSBIDiagram (A := E) where
  H n := K.underlying.homology n
  HC n := (ResolvedCoefficientTensor.ordinaryModel k
    (CyclicCoefficients.cyclicModel.{z} k A) M).homology n
  I n := D.I n ≫ (ordinaryComparisonIso.{u, v, w, z} k A M n).inv
  S n := (ordinaryComparisonIso.{u, v, w, z} k A M (n + 2)).hom ≫
    D.S n ≫ (ordinaryComparisonIso.{u, v, w, z} k A M n).inv
  B n := (ordinaryComparisonIso.{u, v, w, z} k A M n).hom ≫ D.B n
  S_comp_B n := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatSBIDiagram.S_comp_B, comp_zero]
  B_comp_I n := by
    simp only [Category.assoc, NatSBIDiagram.B_comp_I_assoc, zero_comp]
  I_comp_S n := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, NatSBIDiagram.I_comp_S_assoc, zero_comp]

/-- The isomorphism to the native Connes diagram uses the actual constructed
homology comparison and identity on ordinary homology. -/
def ordinarySBIDiagramIso : ordinarySBIDiagram.{u, v, w, z} k A M ≅ D :=
  NatSBIDiagram.Hom.isoOfComponents (fun _ => Iso.refl _)
    (ordinaryComparisonIso.{u, v, w, z} k A M)
    (fun _ => by simp [ordinarySBIDiagram, Category.assoc])
    (fun _ => by simp [ordinarySBIDiagram, Category.assoc])
    (fun _ => by simp [ordinarySBIDiagram, Category.assoc])

/-- The actual alternating coefficient SBI diagram is exact in all degrees. -/
theorem ordinarySBIDiagram_exact : (ordinarySBIDiagram.{u, v, w, z} k A M).Exact := by
  let e := ordinarySBIDiagramIso.{u, v, w, z} k A M
  let h := MixedComplex.coefficientSBIFunctor_exact k M (liftedRegularMixed.{u, v, z} k A)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (ordinaryComparisonIso.{u, v, w, z} k A M (n + 2))
        (ordinaryComparisonIso.{u, v, w, z} k A M n) (Iso.refl _)
        (e.hom.S_naturality n).symm (e.hom.B_naturality n).symm)).2 (h.exact_SB n)
  · intro n
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (ordinaryComparisonIso.{u, v, w, z} k A M n)
        (Iso.refl _) (ordinaryComparisonIso.{u, v, w, z} k A M (n + 1))
        (e.hom.B_naturality n).symm (e.hom.I_naturality (n + 1)).symm)).2 (h.exact_BI n)
  · intro n
    exact (ShortComplex.exact_iff_of_iso
      (ShortComplex.isoMk (Iso.refl _) (ordinaryComparisonIso.{u, v, w, z} k A M (n + 2))
        (ordinaryComparisonIso.{u, v, w, z} k A M n)
        (e.hom.I_naturality (n + 2)).symm (e.hom.S_naturality n).symm)).2 (h.exact_IS n)

/-- Inclusion followed by boundary is the actual original coefficient mixed
operator on ordinary homology. -/
@[reassoc]
theorem ordinarySBI_I_B (n : ℕ) :
    (ordinarySBIDiagram.{u, v, w, z} k A M).I n ≫
      (ordinarySBIDiagram.{u, v, w, z} k A M).B n = K.homologyB n := by
  simp only [ordinarySBIDiagram, Category.assoc, Iso.inv_hom_id_assoc]
  exact K.connes_I_comp_B_eq_homologyB n

variable {A} {B : Type v} [Ring B] [Algebra k B] {M}
  {N : ModuleCat.{max u w} k}

/-- Actual algebra and coefficient maps define the corresponding morphism
of the original alternating coefficient SBI diagrams. -/
def ordinarySBIMap (g : A →ₐ[k] B) (f : M ⟶ N) :
    ordinarySBIDiagram.{u, v, w, z} k A M ⟶ ordinarySBIDiagram.{u, v, w, z} k B N :=
  (ordinarySBIDiagramIso.{u, v, w, z} k A M).hom ≫
    (MixedComplex.connesSBIDiagramFunctor (C := E)).map
      (((MixedComplex.coefficientFunctor k).map f).app (liftedRegularMixed.{u, v, z} k A) ≫
        ((MixedComplex.coefficientFunctor k).obj N).map
          (liftedRegularAlgebraMap.{u, v, z} k A g)) ≫
    (ordinarySBIDiagramIso.{u, v, w, z} k B N).inv

end ModuleCat.Algebra.Hochschild.CyclicConnes
