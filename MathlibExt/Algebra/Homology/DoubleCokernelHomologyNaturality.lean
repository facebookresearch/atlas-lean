/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelNativeReaders

/-!
# Actual native cokernel-chart naturality of arbitrary two-term cochain maps

The original-object readers of an actual native integer-double map
give the native cokernel homology map data. The two native short-complex
diagram Isos commute with those readers, so the actual first-homology
chart is natural. The proof constructs all map data from the cochain map
and uses no assumed desired chart square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual native two-term homology chart retains every original cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$, original morphisms $f:X_0\to X_1$, $g:Y_0\to Y_1$ and an actual native
cochain map $\phi:\operatorname{double}(f)\to\operatorname{double}(g)$ in degrees $0,1$.
Let $\zeta_f:H^1(\operatorname{double}f)\cong\operatorname{coker}f$ be the constructed chart
and $L_\phi$ the native cokernel map earned from the two term readers.
Then $H^1(\phi);\zeta_g=\zeta_f;L_\phi$ on the actual chosen objects.

Source: derived here.
-/
theorem doubleHomologyOneCokernel_naturality (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    homologyMap φ 1 ≫ (doubleHomologyOneCokernel g).hom =
      (doubleHomologyOneCokernel f).hom ≫ doubleReadCokernel φ := by
  let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let L := double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let Sf := ShortComplex.mk f (0 : X₁ ⟶ (0 : C)) (by simp)
  let Sg := ShortComplex.mk g (0 : Y₁ ⟶ (0 : C)) (by simp)
  let ψ : Sf ⟶ Sg := ShortComplex.homMk (doubleReadZero φ) (doubleReadOne φ)
    (𝟙 (0 : C)) (doubleRead_difference φ).symm (by simp)
  let hf := ShortComplex.LeftHomologyData.ofHasCokernel Sf rfl
  let hg := ShortComplex.LeftHomologyData.ofHasCokernel Sg rfl
  let γ : ShortComplex.LeftHomologyMapData ψ hf hg :=
    { φK := doubleReadOne φ
      φH := doubleReadCokernel φ
      commi := by
        change doubleReadOne φ ≫ 𝟙 _ = 𝟙 _ ≫ doubleReadOne φ
        simp only [Category.comp_id, Category.id_comp]
      commf' := by
        change f ≫ doubleReadOne φ = doubleReadZero φ ≫ g
        exact doubleRead_difference φ
      commπ := by
        change cokernel.π f ≫ doubleReadCokernel φ = doubleReadOne φ ≫ cokernel.π g
        exact doubleReadCokernel_projection φ }
  let kφ := (shortComplexFunctor' C (ComplexShape.up ℤ) 0 1 2).map φ
  have he : kφ ≫ (doubleCokernelDiagramIso g).hom =
      (doubleCokernelDiagramIso f).hom ≫ ψ := by
    apply ShortComplex.hom_ext
    · change φ.f 0 ≫ (doubleXIso₀ g _).hom = (doubleXIso₀ f _).hom ≫ doubleReadZero φ
      simp only [doubleReadZero, Category.assoc, Iso.hom_inv_id_assoc]
    · change φ.f 1 ≫ (doubleXIso₁ g _ (by decide)).hom =
        (doubleXIso₁ f _ (by decide)).hom ≫ doubleReadOne φ
      simp only [doubleReadOne, Category.assoc, Iso.hom_inv_id_assoc]
    · exact (isZero_double_X f
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (2 : ℤ)
        (by decide) (by decide)).eq_of_src _ _
  have hh := congrArg (fun q => ShortComplex.homologyMap q) he
  simp only [ShortComplex.homologyMap_comp] at hh
  have hi : (ComplexShape.up ℤ).prev (1 : ℤ) = 0 :=
    (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))
  have hk : (ComplexShape.up ℤ).next (1 : ℤ) = 2 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (1 : ℤ) 2 (by norm_num))
  let cf := K.homologyIsoSc' 0 1 2 hi hk
  let cg := L.homologyIsoSc' 0 1 2 hi hk
  let ef := ShortComplex.homologyMap (doubleCokernelDiagramIso f).hom
  let eg := ShortComplex.homologyMap (doubleCokernelDiagramIso g).hom
  have hc : homologyMap φ 1 ≫ cg.hom = cf.hom ≫ ShortComplex.homologyMap kφ := by
    simpa [homologyFunctorIso', homologyFunctorIso, homologyIsoSc', natIsoSc',
      isoSc', Functor.isoWhiskerRight] using
      (homologyFunctorIso' (C := C) (c := ComplexShape.up ℤ)
        (i := (0 : ℤ)) (j := 1) (k := 2) hi hk).hom.naturality φ
  have hγ : ShortComplex.homologyMap ψ ≫ hg.homologyIso.hom =
      hf.homologyIso.hom ≫ doubleReadCokernel φ := γ.homologyMap_comm
  have result :
      homologyMap φ 1 ≫ cg.hom ≫ eg ≫ hg.homologyIso.hom =
        cf.hom ≫ ef ≫ hf.homologyIso.hom ≫ doubleReadCokernel φ := by
    calc
      _ = cf.hom ≫ ShortComplex.homologyMap kφ ≫ eg ≫ hg.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => q ≫ eg ≫ hg.homologyIso.hom) hc
      _ = cf.hom ≫ ef ≫ ShortComplex.homologyMap ψ ≫ hg.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => cf.hom ≫ q ≫ hg.homologyIso.hom) hh
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun q => cf.hom ≫ ef ≫ q) hγ
  simpa only [doubleHomologyOneCokernel, Iso.trans_hom, Category.assoc] using result

end HomologicalComplex
