/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelBoundaryEdges
public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact coefficient transport of the original boundary maps

Finite-limit and finite-colimit preservation provide the native cycles,
homology and kernel comparisons. Their composition gives the comparison
between the image of the original boundary and the boundary of the mapped
complex. Inclusion and differential equations determine the comparison
and its naturality. Both original short-complex rows are transported.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD w

namespace HomologicalComplex.KernelBoundary

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Cycle comparison for exact coefficients.** Let $F:\mathcal C\to\mathcal D$ be additive between
abelian categories and preserve finite limits and finite colimits. Fix a complex shape $c$ on
$I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. For a complex $K$ and degree $i$, the existing
cycle comparison is $Z_i(FK)\cong F(Z_iK)$.

Source: derived here. -/
def exactCyclesIso (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).cycles i ≅ F.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso F

/-- **Homology comparison for exact coefficients.** Let $F:\mathcal C\to\mathcal D$ be additive
between abelian categories and preserve finite limits and finite colimits. Fix a complex shape
$c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. For a complex $K$ and degree $i$, the
existing homology comparison is $H_i(FK)\cong F(H_iK)$.

Source: derived here. -/
def exactHomologyIso (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (HomologicalComplex.mapHomologyFunctorIso i F).app K

@[reassoc]
theorem exactCyclesIso_hom_iCycles (K : HomologicalComplex C c) (i : I) :
    (exactCyclesIso F K i).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  ShortComplex.mapCyclesIso_hom_iCycles (K.sc i) F

@[reassoc]
theorem exactCyclesIso_inv_iCycles (K : HomologicalComplex C c) (i : I) :
    (exactCyclesIso F K i).inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) := by
  rw [← exactCyclesIso_hom_iCycles F K i, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

/-- **Kernel comparison of homology projections.** Let $F:\mathcal C\to\mathcal D$ be additive
between abelian categories and preserve finite limits and finite colimits. Fix a complex shape
$c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. The cycles and homology comparisons
identify $B_i(FK)$ with $\ker(F(\pi_i:Z_iK\to H_iK))$.

Source: derived here. -/
def exactBoundaryKernelIso (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).boundaries i ≅
      kernel (F.map (K.homologyπ i)) :=
  kernel.mapIso (((F.mapHomologicalComplex c).obj K).homologyπ i)
    (F.map (K.homologyπ i)) (exactCyclesIso F K i) (exactHomologyIso F K i)
    (by exact CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom (K.sc i) F)

/-- **Boundary comparison for exact coefficients.** Let $F:\mathcal C\to\mathcal D$ be additive
between abelian categories and preserve finite limits and finite colimits. Fix a complex shape
$c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. Preservation of kernels and the
cycles-homology comparison give the canonical isomorphism $e_i:F(B_iK)\cong B_i(FK)$.

Source: derived here. -/
def exactBoundaryIso (K : HomologicalComplex C c) (i : I) :
    F.obj (K.boundaries i) ≅
      ((F.mapHomologicalComplex c).obj K).boundaries i :=
  PreservesKernel.iso F (K.homologyπ i) ≪≫ (exactBoundaryKernelIso F K i).symm

@[reassoc]
theorem exactBoundaryIso_hom_ι_cycles (K : HomologicalComplex C c) (i : I) :
    (exactBoundaryIso F K i).hom ≫
        kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
          (exactCyclesIso F K i).hom = F.map (kernel.ι (K.homologyπ i)) := by
  let k := PreservesKernel.iso F (K.homologyπ i)
  let a := exactBoundaryKernelIso F K i
  let e := exactCyclesIso F K i
  have ha : a.inv ≫ kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) =
      kernel.ι (F.map (K.homologyπ i)) ≫ e.inv := kernel.lift_ι _ _ _
  have hk : k.hom ≫ kernel.ι (F.map (K.homologyπ i)) =
      F.map (kernel.ι (K.homologyπ i)) := by
    apply (cancel_epi k.inv).1
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact (PreservesKernel.iso_inv_ι F (K.homologyπ i)).symm
  change (k.hom ≫ a.inv) ≫
      kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫ e.hom = _
  calc
    _ = k.hom ≫
        (a.inv ≫ kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i)) ≫ e.hom := by
      simp only [Category.assoc]
    _ = k.hom ≫ (kernel.ι (F.map (K.homologyπ i)) ≫ e.inv) ≫ e.hom := by rw [ha]
    _ = k.hom ≫ kernel.ι (F.map (K.homologyπ i)) := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := hk

@[reassoc]
theorem exactBoundaryIso_hom_ι (K : HomologicalComplex C c) (i : I) :
    (exactBoundaryIso F K i).hom ≫
        kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) =
      F.map (kernel.ι (K.homologyπ i)) ≫ (exactCyclesIso F K i).inv := by
  apply (cancel_mono (exactCyclesIso F K i).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact exactBoundaryIso_hom_ι_cycles F K i

@[reassoc]
theorem exactBoundaryIso_hom_inclusion (K : HomologicalComplex C c) (i : I) :
    (exactBoundaryIso F K i).hom ≫ inclusion ((F.mapHomologicalComplex c).obj K) i =
      F.map (inclusion K i) := by
  calc
    _ = (exactBoundaryIso F K i).hom ≫
        kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
          ((exactCyclesIso F K i).hom ≫ F.map (K.iCycles i)) := by
      rw [inclusion, exactCyclesIso_hom_iCycles]
    _ = ((exactBoundaryIso F K i).hom ≫
        kernel.ι (((F.mapHomologicalComplex c).obj K).homologyπ i) ≫
          (exactCyclesIso F K i).hom) ≫ F.map (K.iCycles i) := by
      simp only [Category.assoc]
    _ = F.map (kernel.ι (K.homologyπ i)) ≫ F.map (K.iCycles i) := by
      rw [exactBoundaryIso_hom_ι_cycles]
    _ = _ := by rw [inclusion, Functor.map_comp]

/-- **Compatibility with the original differential factor.** Let $F:\mathcal C\to\mathcal D$ be
additive between abelian categories and preserve finite limits and finite colimits. Fix a
complex shape $c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. For every complex $K$ and
pair $i,j$, the comparison $e_j:F(B_jK)\cong B_j(FK)$ satisfies $e_j\circ
F(b^K_{ij})=b^{FK}_{ij}$.

Source: derived here. -/
@[reassoc]
theorem exactBoundaryIso_toBoundary (K : HomologicalComplex C c) (i j : I) :
    F.map (toBoundary K i j) ≫ (exactBoundaryIso F K j).hom =
      toBoundary ((F.mapHomologicalComplex c).obj K) i j := by
  apply (cancel_mono (inclusion ((F.mapHomologicalComplex c).obj K) j)).1
  rw [Category.assoc, exactBoundaryIso_hom_inclusion, ← F.map_comp,
    toBoundary_inclusion, toBoundary_inclusion]
  rfl

@[reassoc]
theorem exactCyclesIso_inv_homologyπ (K : HomologicalComplex C c) (i : I) :
    (exactCyclesIso F K i).inv ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i =
      F.map (K.homologyπ i) ≫ (exactHomologyIso F K i).inv := by
  have h : ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
      (exactHomologyIso F K i).hom =
    (exactCyclesIso F K i).hom ≫ F.map (K.homologyπ i) :=
    CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom (K.sc i) F
  apply (cancel_mono (exactHomologyIso F K i).hom).1
  rw [Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Naturality of the boundary comparison.** Let $F:\mathcal C\to\mathcal D$ be additive between
abelian categories and preserve finite limits and finite colimits. Fix a complex shape $c$ on
$I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. For a complex map $\varphi:K\to L$, the
comparisons satisfy $B_i(F\varphi)\circ e_i^K=e_i^L\circ F(B_i\varphi)$.

Source: derived here. -/
@[reassoc]
theorem exactBoundaryIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : I) :
    F.map (map φ i) ≫ (exactBoundaryIso F L i).hom =
      (exactBoundaryIso F K i).hom ≫ map ((F.mapHomologicalComplex c).map φ) i := by
  apply (cancel_mono (inclusion ((F.mapHomologicalComplex c).obj L) i)).1
  calc
    _ = F.map (map φ i) ≫ F.map (inclusion L i) := by
      rw [Category.assoc, exactBoundaryIso_hom_inclusion]
    _ = F.map (map φ i ≫ inclusion L i) := (F.map_comp _ _).symm
    _ = F.map (inclusion K i ≫ φ.f i) := congrArg F.map (map_inclusion φ i)
    _ = F.map (inclusion K i) ≫ F.map (φ.f i) := F.map_comp _ _
    _ = ((exactBoundaryIso F K i).hom ≫
        inclusion ((F.mapHomologicalComplex c).obj K) i) ≫ F.map (φ.f i) := by
      rw [exactBoundaryIso_hom_inclusion]
    _ = _ := by
      simpa only [Category.assoc] using
        (congrArg
          (fun a : ((F.mapHomologicalComplex c).obj K).boundaries i ⟶
            ((F.mapHomologicalComplex c).obj L).X i => (exactBoundaryIso F K i).hom ≫ a)
          (map_inclusion ((F.mapHomologicalComplex c).map φ) i)).symm

/-- **Natural exact-coefficient boundary comparison.** Let $F:\mathcal C\to\mathcal D$ be additive
between abelian categories and preserve finite limits and finite colimits. Fix a complex shape
$c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. The component isomorphisms form a natural
isomorphism between the functors $K\mapsto B_i(FK)$ and $K\mapsto F(B_iK)$.

Source: derived here. -/
def exactBoundaryFunctorIso (i : I) :
    F.mapHomologicalComplex c ⋙ functor D c i ≅ functor C c i ⋙ F :=
  NatIso.ofComponents (fun K => (exactBoundaryIso F K i).symm)
    (by
      intro K L φ
      apply (cancel_mono (exactBoundaryIso F L i).hom).1
      change (map ((F.mapHomologicalComplex c).map φ) i ≫
          (exactBoundaryIso F L i).inv) ≫ (exactBoundaryIso F L i).hom =
        ((exactBoundaryIso F K i).inv ≫ F.map (map φ i)) ≫
          (exactBoundaryIso F L i).hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc, exactBoundaryIso_naturality, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp])

/-- **Exact-coefficient comparison of outgoing rows.** Let $F:\mathcal C\to\mathcal D$ be additive
between abelian categories and preserve finite limits and finite colimits. Fix a complex shape
$c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. For every $K,i,j$, the image under $F$ of
$Z_i(K)\to K_i\to B_j(K)$ is canonically isomorphic to the corresponding row of $FK$.

Source: derived here. -/
def exactOutgoingRowIso (K : HomologicalComplex C c) (i j : I) :
    (outgoingRow K i j).map F ≅ outgoingRow ((F.mapHomologicalComplex c).obj K) i j :=
  ShortComplex.isoMk (exactCyclesIso F K i).symm (Iso.refl _)
    (exactBoundaryIso F K j)
    (by simpa only [Category.comp_id] using exactCyclesIso_inv_iCycles F K i)
    (by simpa only [Category.id_comp] using (exactBoundaryIso_toBoundary F K i j).symm)

/-- **Exact-coefficient comparison of cycle rows.** Let $F:\mathcal C\to\mathcal D$ be additive
between abelian categories and preserve finite limits and finite colimits. Fix a complex shape
$c$ on $I$, and write $B_i(K)=\ker(Z_i(K)\to H_i(K))$. For every $K,i$, the image under $F$ of
$B_i(K)\to Z_i(K)\to H_i(K)$ is canonically isomorphic to the corresponding row of $FK$.

Source: derived here. -/
def exactCycleRowIso (K : HomologicalComplex C c) (i : I) :
    (cycleRow K i).map F ≅ cycleRow ((F.mapHomologicalComplex c).obj K) i :=
  ShortComplex.isoMk (exactBoundaryIso F K i) (exactCyclesIso F K i).symm
    (exactHomologyIso F K i).symm
    (exactBoundaryIso_hom_ι F K i) (exactCyclesIso_inv_homologyπ F K i)

theorem outgoingRow_shortExact_map (K : HomologicalComplex C c) (i j : I)
    (h : (outgoingRow K i j).ShortExact) :
    (outgoingRow ((F.mapHomologicalComplex c).obj K) i j).ShortExact :=
  ShortComplex.shortExact_of_iso (exactOutgoingRowIso F K i j) (h.map_of_exact F)

end HomologicalComplex.KernelBoundary
