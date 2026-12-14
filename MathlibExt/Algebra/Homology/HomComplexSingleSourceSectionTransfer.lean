/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.KernelSectionTransfer
public import MathlibExt.Algebra.Homology.HomComplexSingleSourceKernel

/-!
# Original cochain coordinates of section kernel transfer

The native section transfer between two coefficient kernels acts on
single-source cochains by its actual original inclusion correction. The
same formula holds for the homogeneous differential. Closed cochains are
carried to closed cochains by the original complex map.

An additive coefficient functor carries this original transfer square
through native cochain mapping and the actual kernel comparisons. Its
source is the mapped original source complex, with no Hom-exchange
isomorphism or alternative point model assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.HomComplex.Cochain

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (U : C) {K L : CochainComplex C ℤ} (f g : K ⟶ L)
  (s : L ⟶ K) (hs : s ≫ g = 𝟙 L) (n : ℤ)

local notation "S" => (HomologicalComplex.single C (.up ℤ) 0).obj U

/-- The actual native transfer computes the original ambient coordinate
minus its second coefficient-map/section correction. -/
theorem singleSourceHomAddEquiv_kernelSectionTransfer_ι
    (z : Cochain S (kernel f) n) :
    singleSourceHomAddEquiv U (kernel g) n
        (z.comp (ofHom (kernelSectionTransfer f g s hs)) (add_zero n)) ≫
          (kernel.ι g).f n =
      singleSourceHomAddEquiv U (kernel f) n z ≫ (kernel.ι f).f n -
        singleSourceHomAddEquiv U (kernel f) n z ≫ (kernel.ι f).f n ≫ g.f n ≫ s.f n := by
  have hι := congrArg (fun a : kernel f ⟶ K => a.f n) (kernelSectionTransfer_ι f g s hs)
  change (kernelSectionTransfer f g s hs).f n ≫ (kernel.ι g).f n =
    (kernel.ι f).f n - (kernel.ι f).f n ≫ g.f n ≫ s.f n at hι
  rw [singleSourceHomAddEquiv_comp_ofHom, Category.assoc, hι, Preadditive.comp_sub]

/-- The differential has the same actual correction, read through the
original coefficient-kernel inclusion and ambient differential. -/
theorem singleSourceHomAddEquiv_kernelSectionTransfer_δ_ι
    (z : Cochain S (kernel f) n) :
    singleSourceHomAddEquiv U (kernel g) (n + 1)
        (HomComplex.δ n (n + 1)
          (z.comp (ofHom (kernelSectionTransfer f g s hs)) (add_zero n))) ≫
            (kernel.ι g).f (n + 1) =
      (singleSourceHomAddEquiv U (kernel f) n z ≫ (kernel.ι f).f n) ≫ K.d n (n + 1) -
        (singleSourceHomAddEquiv U (kernel f) n z ≫ (kernel.ι f).f n) ≫
          K.d n (n + 1) ≫ g.f (n + 1) ≫ s.f (n + 1) := by
  have hd := congrArg (fun a : U ⟶ (kernel f).X (n + 1) => a ≫ (kernel.ι f).f (n + 1))
    (singleSourceHomAddEquiv_δ U (kernel f) n z)
  rw [Category.assoc, ← (kernel.ι f).comm, ← Category.assoc] at hd
  have hd' := congrArg (fun a : U ⟶ K.X (n + 1) => a ≫ g.f (n + 1) ≫ s.f (n + 1)) hd
  simp only [Category.assoc] at hd'
  rw [HomComplex.δ_comp_ofHom, singleSourceHomAddEquiv_kernelSectionTransfer_ι]
  simp only [hd, hd', Category.assoc]

/-- Closedness is preserved by the actual transfer complex morphism;
the homology comparison does not replace this original cochain equation. -/
theorem kernelSectionTransfer_closed (z : Cochain S (kernel f) n)
    (hz : HomComplex.δ n (n + 1) z = 0) :
    HomComplex.δ n (n + 1)
      (z.comp (ofHom (kernelSectionTransfer f g s hs)) (add_zero n)) = 0 := by
  rw [HomComplex.δ_comp_ofHom, hz, Cochain.zero_comp]

variable {D : Type uD} [Category.{vD} D] [Abelian D] (Φ : C ⥤ D) [Φ.Additive]
  {P : CochainComplex C ℤ}

/-- The actual original homogeneous kernel transfer commutes with native
cochain mapping and both original coefficient-kernel comparison maps. -/
theorem kernelSectionTransfer_cochain_functor (z : Cochain P (kernel f) n) :
    ((z.comp (ofHom (kernelSectionTransfer f g s hs)) (add_zero n)).map Φ).comp
        (ofHom (kernelComparison g (Φ.mapHomologicalComplex (.up ℤ)))) (add_zero n) =
      ((z.map Φ).comp (ofHom (kernelComparison f (Φ.mapHomologicalComplex (.up ℤ))))
        (add_zero n)).comp
          (ofHom (kernelSectionTransfer ((Φ.mapHomologicalComplex (.up ℤ)).map f)
            ((Φ.mapHomologicalComplex (.up ℤ)).map g)
            ((Φ.mapHomologicalComplex (.up ℤ)).map s)
            (by rw [← Functor.map_comp, hs, Functor.map_id]))) (add_zero n) := by
  have hm := congrArg
    (fun a => (z.map Φ).comp (ofHom a) (add_zero n))
    (kernelSectionTransfer_functor f g s hs (Φ.mapHomologicalComplex (.up ℤ)))
  simpa only [Cochain.map_comp, Cochain.map_ofHom,
    comp_assoc_of_second_is_zero_cochain, ofHom_comp] using hm

end CochainComplex.HomComplex.Cochain
