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

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Homotopies between maps of kernel complexes

Let `a : K₁ ⟶ K₀` and `b : L₁ ⟶ L₀` be maps of complexes of an arbitrary shape.
A homotopy between maps `K₁ ⟶ L₁` restricts to the native maps `kernel a ⟶ kernel b`
when its components, preceded by the original inclusion of `a`, are annihilated by `b`.

The components are constructed with `kernel.lift` and the native evaluation comparison.
Their inclusion equation determines the restricted homotopy. Compatible homotopies on the
two pairs of complexes earn the annihilation condition. Only preadditivity and finite
limits are required; the category, morphism and index universes are independent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteLimits C]
variable {I : Type w} {c : ComplexShape I}
variable {K₀ K₁ L₀ L₁ : HomologicalComplex C c}

/-- A graded homotopy component restricts to the target kernel when its composite
with the original source inclusion is annihilated by the target map. -/
def kernelMapComponent (a : K₁ ⟶ K₀) (b : L₁ ⟶ L₀)
    (h : ∀ i j, K₁.X i ⟶ L₁.X j)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ h i j ≫ b.f j = 0)
    (i j : I) : (kernel a).X i ⟶ (kernel b).X j :=
  kernel.lift ((HomologicalComplex.eval C c j).map b)
      ((kernel.ι a).f i ≫ h i j)
      (by simpa only [HomologicalComplex.eval_map, Category.assoc] using hzero i j) ≫
    (PreservesKernel.iso (HomologicalComplex.eval C c j) b).inv

/-- The constructed component retains the original kernel inclusions in both degrees. -/
@[reassoc]
theorem kernelMapComponent_ι (a : K₁ ⟶ K₀) (b : L₁ ⟶ L₀)
    (h : ∀ i j, K₁.X i ⟶ L₁.X j)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ h i j ≫ b.f j = 0) (i j : I) :
    kernelMapComponent a b h hzero i j ≫ (kernel.ι b).f j =
      (kernel.ι a).f i ≫ h i j := by
  change kernelMapComponent a b h hzero i j ≫
    (HomologicalComplex.eval C c j).map (kernel.ι b) = _
  unfold kernelMapComponent
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]

/-- A homotopy restricts to the actual native maps between two kernels. The endpoint maps
are induced by the given commuting squares, rather than supplied on the kernel. -/
def kernelMapHomotopy (a : K₁ ⟶ K₀) (b : L₁ ⟶ L₀)
    {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f₀ = f ≫ b) (hg : a ≫ g₀ = g ≫ b) (H : Homotopy f g)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ H.hom i j ≫ b.f j = 0) :
    Homotopy (kernel.map a b f f₀ hf) (kernel.map a b g g₀ hg) := by
  let h := kernelMapComponent a b H.hom hzero
  have hι : (fun i j => h i j ≫ (kernel.ι b).f j) =
      (fun i j => (kernel.ι a).f i ≫ H.hom i j) := by
    funext i j
    exact kernelMapComponent_ι a b H.hom hzero i j
  refine { hom := h, zero := ?_, comm := ?_ }
  · intro i j hij
    apply (cancel_mono ((kernel.ι b).f j)).mp
    rw [kernelMapComponent_ι, H.zero i j hij, comp_zero, zero_comp]
  · intro i
    have hfι : kernel.map a b f f₀ hf ≫ kernel.ι b = kernel.ι a ≫ f :=
      kernel.lift_ι _ _ _
    have hgι : kernel.map a b g g₀ hg ≫ kernel.ι b = kernel.ι a ≫ g :=
      kernel.lift_ι _ _ _
    have hfi : (kernel.map a b f f₀ hf).f i ≫ (kernel.ι b).f i =
        (kernel.ι a).f i ≫ f.f i := by
      simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i) hfι
    have hgi : (kernel.map a b g g₀ hg).f i ≫ (kernel.ι b).f i =
        (kernel.ι a).f i ≫ g.f i := by
      simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i) hgι
    have hd := congrArg (dNext i) hι
    rw [dNext_comp_right, dNext_comp_left] at hd
    have hp := congrArg (prevD i) hι
    rw [prevD_comp_right, prevD_comp_left] at hp
    apply (cancel_mono ((kernel.ι b).f i)).mp
    simp only [Preadditive.add_comp, hfi, hgi, hd, hp]
    simpa only [Preadditive.comp_add] using
      congrArg (fun t => (kernel.ι a).f i ≫ t) (H.comm i)

/-- The restricted homotopy is characterized degree by degree by the original inclusions. -/
@[reassoc]
theorem kernelMapHomotopy_ι (a : K₁ ⟶ K₀) (b : L₁ ⟶ L₀)
    {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f₀ = f ≫ b) (hg : a ≫ g₀ = g ≫ b) (H : Homotopy f g)
    (hzero : ∀ i j, (kernel.ι a).f i ≫ H.hom i j ≫ b.f j = 0) (i j : I) :
    (kernelMapHomotopy a b hf hg H hzero).hom i j ≫ (kernel.ι b).f j =
      (kernel.ι a).f i ≫ H.hom i j :=
  kernelMapComponent_ι a b H.hom hzero i j

/-- Compatible homotopies on the source and target pairs restrict to a homotopy between
the native kernel maps. Compatibility earns annihilation by the target map. -/
def kernelMapHomotopyOfCompatible (a : K₁ ⟶ K₀) (b : L₁ ⟶ L₀)
    {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f₀ = f ≫ b) (hg : a ≫ g₀ = g ≫ b)
    (H : Homotopy f g) (H₀ : Homotopy f₀ g₀)
    (hcompat : ∀ i j, H.hom i j ≫ b.f j = a.f i ≫ H₀.hom i j) :
    Homotopy (kernel.map a b f f₀ hf) (kernel.map a b g g₀ hg) :=
  kernelMapHomotopy a b hf hg H (by
    intro i j
    have ha : (kernel.ι a).f i ≫ a.f i = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun t => t.f i) (kernel.condition a)
    rw [hcompat i j, ← Category.assoc, ha, zero_comp])

end Homotopy
