/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.KernelOfSplitBlockMap
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Additive functors on the computed split-block kernel

An additive functor preserves the actual kernel constructed from a split-block
comparison. The proof constructs its section and kernel retraction and then
maps their identities. This gives an actual kernel in the target category
without a global kernel-preservation assumption.

When the target canonical kernel exists, the mapped inclusion gives a canonical
Isomorphism. This Isomorphism is natural in every coefficient transformation
between the additive functors. The source and target category universes are
independent. Preservation of K-injectivity is a separate question.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {A B I J Z : C}

local notation "K₀" => A ⊞ Z
local notation "E₀" => I ⊞ (B ⊞ Z)

/-- **An additive functor preserves the computed block kernel.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let `D` be
preadditive, and let `F : C ⥤ D` be additive. In `C` take structural Isos
`eA : A ≅ I`, `eB : B ≅ J`, a map `g : I ⟶ J`, and
`m : A ⊞ Z ⟶ B ⊞ Z` that sends the second inclusion to the second inclusion.
Define \(k=(\mathrm{fst};e_A,m)\) and \(f=(g,-\mathrm{fst};e_B)\),
and assume \(f\circ k=0\).

The actual mapped fork \(F(A\oplus Z)\xrightarrow{F(k)}F(E_0)\)
is a kernel of \(F(f)\). The proof uses the computed block kernel and
an explicit section; it does not assume that `F` preserves arbitrary kernels.

Source: derived here. -/
def additiveMappedSplitBlockIsKernel (F : C ⥤ D) [F.Additive]
    (eA : A ≅ I) (eB : B ≅ J) (g : I ⟶ J) (m : A ⊞ Z ⟶ B ⊞ Z)
    (hm : (biprod.inr : Z ⟶ A ⊞ Z) ≫ m = biprod.inr)
    (hzero : biprod.lift (biprod.fst ≫ eA.hom) m ≫
      biprod.desc g (-(biprod.fst ≫ eB.hom)) = 0) :
    IsLimit (KernelFork.ofι (F.map (biprod.lift (biprod.fst ≫ eA.hom) m))
      (show F.map (biprod.lift (biprod.fst ≫ eA.hom) m) ≫
          F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))) = 0 by
        rw [← F.map_comp, hzero, F.map_zero])) := by
  let k : K₀ ⟶ E₀ := biprod.lift (biprod.fst ≫ eA.hom) m
  let f : E₀ ⟶ J := biprod.desc g (-(biprod.fst ≫ eB.hom))
  let s : J ⟶ E₀ := -(eB.inv ≫ biprod.inl ≫ biprod.inr)
  have hs : s ≫ f = 𝟙 J := by simp [s, f, Category.assoc]
  let h := kernelOfSplitBlockMap eA eB g m hm hzero
  have hd : (𝟙 E₀ - f ≫ s) ≫ f = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs,
      Category.comp_id, sub_self]
  let r : E₀ ⟶ K₀ := h.lift (KernelFork.ofι (𝟙 E₀ - f ≫ s) hd)
  have hr : r ≫ k = 𝟙 E₀ - f ≫ s := Fork.IsLimit.lift_ι h _
  have hk : k ≫ r = 𝟙 K₀ := by
    apply Fork.IsLimit.hom_ext h
    calc
      _ = k ≫ (r ≫ k) := Category.assoc _ _ _
      _ = k ≫ (𝟙 E₀ - f ≫ s) := congrArg (fun t => k ≫ t) hr
      _ = k := by
        rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hzero,
          zero_comp, sub_zero]
      _ = (𝟙 K₀) ≫ k := (Category.id_comp k).symm
  have hrF : F.map r ≫ F.map k = 𝟙 (F.obj E₀) - F.map f ≫ F.map s := by
    simpa only [Functor.map_comp, Functor.map_sub, Functor.map_id] using congrArg F.map hr
  have hkF : F.map k ≫ F.map r = 𝟙 (F.obj K₀) := by
    simpa only [Functor.map_comp, Functor.map_id] using congrArg F.map hk
  refine Fork.IsLimit.mk _ (fun t => t.ι ≫ F.map r) ?_ ?_
  · intro t
    have ht : t.ι ≫ F.map f = 0 := by simpa using t.condition
    rw [Category.assoc, hrF, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, ht, zero_comp, sub_zero]
  · intro t l hl
    calc
      l = l ≫ 𝟙 (F.obj K₀) := (Category.comp_id l).symm
      _ = l ≫ (F.map k ≫ F.map r) := congrArg (fun v => l ≫ v) hkF.symm
      _ = (l ≫ F.map k) ≫ F.map r := (Category.assoc _ _ _).symm
      _ = t.ι ≫ F.map r := congrArg (fun v => v ≫ F.map r) hl

/-- **The actual canonical kernel of the mapped block comparison.**

**Hypotheses.** Use preadditive categories `C,D`, binary biproducts in `C`,
an additive `F : C ⥤ D`, and the structural block data `eA,eB,g,m` with
the second-inclusion equation and \(f\circ k=0\) from the preceding result.
Assume the canonical kernel of the actual map `F.map f` exists in `D`.

The computed mapped inclusion constructs the Isomorphism
\(F(A\oplus Z)\cong\ker(F(f))\), with forward map
\(\operatorname{kernel.lift}(F(f),F(k))\). No Isomorphism of kernel
objects is supplied as a hypothesis.

Source: derived here. -/
def additiveMappedSplitBlockKernelIso (F : C ⥤ D) [F.Additive]
    (eA : A ≅ I) (eB : B ≅ J) (g : I ⟶ J) (m : A ⊞ Z ⟶ B ⊞ Z)
    (hm : (biprod.inr : Z ⟶ A ⊞ Z) ≫ m = biprod.inr)
    (hzero : biprod.lift (biprod.fst ≫ eA.hom) m ≫
      biprod.desc g (-(biprod.fst ≫ eB.hom)) = 0)
    [HasKernel (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))] :
    F.obj K₀ ≅ kernel (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom)))) where
  hom := kernel.lift (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))
    (F.map (biprod.lift (biprod.fst ≫ eA.hom) m))
    (by rw [← F.map_comp, hzero, F.map_zero])
  inv := (additiveMappedSplitBlockIsKernel F eA eB g m hm hzero).lift
    (KernelFork.ofι (kernel.ι (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom)))))
      (kernel.condition (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))))
  hom_inv_id := by
    apply Fork.IsLimit.hom_ext (additiveMappedSplitBlockIsKernel F eA eB g m hm hzero)
    simp [Category.assoc, Fork.IsLimit.lift_ι, kernel.lift_ι]
  inv_hom_id := by
    apply kernel.hom_ext
    simp [Category.assoc, Fork.IsLimit.lift_ι, kernel.lift_ι]

/-- **The computed mapped-kernel Iso is coefficient-natural.**

**Hypotheses.** Let `C,D` be preadditive, with binary biproducts in `C`,
and let `F,F' : C ⥤ D` be additive. Use the actual split-block maps `k,f`
defined by structural `eA,eB,g,m`, with the second-inclusion and zero-composite
equations above. Let `τ : F ⟶ F'` be arbitrary and assume the canonical
kernels of `F.map f` and `F'.map f` exist.

For the constructed Isos \(e_F,e_{F'}\) and the actual native kernel map,
\(e_{F'}.\mathrm{hom}\circ\tau_{A\oplus Z}
=\operatorname{kernel.map}(\tau_{E_0},\tau_J)\circ e_F.\mathrm{hom}\).
The kernel-map square is exactly naturality of `τ` at the original map `f`.

Source: derived here. -/
@[reassoc]
theorem additiveMappedSplitBlockKernelIso_hom_naturality
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (τ : F ⟶ F')
    (eA : A ≅ I) (eB : B ≅ J) (g : I ⟶ J) (m : A ⊞ Z ⟶ B ⊞ Z)
    (hm : (biprod.inr : Z ⟶ A ⊞ Z) ≫ m = biprod.inr)
    (hzero : biprod.lift (biprod.fst ≫ eA.hom) m ≫
      biprod.desc g (-(biprod.fst ≫ eB.hom)) = 0)
    [HasKernel (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))]
    [HasKernel (F'.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))] :
    τ.app K₀ ≫ (additiveMappedSplitBlockKernelIso F' eA eB g m hm hzero).hom =
      (additiveMappedSplitBlockKernelIso F eA eB g m hm hzero).hom ≫
        kernel.map (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))
          (F'.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))
          (τ.app E₀) (τ.app J)
          (τ.naturality (biprod.desc g (-(biprod.fst ≫ eB.hom)))) := by
  apply kernel.hom_ext
  simpa [additiveMappedSplitBlockKernelIso, Category.assoc] using
    (τ.naturality (biprod.lift (biprod.fst ≫ eA.hom) m)).symm

/-- **The computed Iso agrees with the native kernel comparison.**

**Hypotheses.** Let `C` be preadditive with binary biproducts, let `D` be
preadditive, and let `F : C ⥤ D` be additive. Use the actual structural block
data `eA,eB,g,m`, its second-inclusion equation, and the zero composite
\(f\circ k=0\). Assume the canonical kernels of `f` and `F.map f` exist,
and that `F` preserves the kernel-limit diagram of this actual map `f`.

If \(e_1:A\oplus Z\cong\ker(f)\) and
\(e_F:F(A\oplus Z)\cong\ker(F(f))\) are the computed Isos, then
\(F(e_1)\,;\operatorname{PreservesKernel.iso}(F,f)=e_F\).
Both sides have the actual mapped inclusion `F.map k` as their forward map
after the canonical kernel inclusion. No kernel-Iso is supplied as input.

Source: derived here. -/
theorem additiveMappedSplitBlockKernelIso_eq_native (F : C ⥤ D) [F.Additive]
    (eA : A ≅ I) (eB : B ≅ J) (g : I ⟶ J) (m : A ⊞ Z ⟶ B ⊞ Z)
    (hm : (biprod.inr : Z ⟶ A ⊞ Z) ≫ m = biprod.inr)
    (hzero : biprod.lift (biprod.fst ≫ eA.hom) m ≫
      biprod.desc g (-(biprod.fst ≫ eB.hom)) = 0)
    [HasKernel (biprod.desc g (-(biprod.fst ≫ eB.hom)))]
    [HasKernel (F.map (biprod.desc g (-(biprod.fst ≫ eB.hom))))]
    [PreservesLimit (parallelPair (biprod.desc g (-(biprod.fst ≫ eB.hom))) 0) F] :
    F.mapIso (additiveMappedSplitBlockKernelIso (𝟭 C) eA eB g m hm hzero) ≪≫
        PreservesKernel.iso F (biprod.desc g (-(biprod.fst ≫ eB.hom))) =
      additiveMappedSplitBlockKernelIso F eA eB g m hm hzero := by
  apply Iso.ext
  change F.map (additiveMappedSplitBlockKernelIso (𝟭 C) eA eB g m hm hzero).hom ≫
      (PreservesKernel.iso F (biprod.desc g (-(biprod.fst ≫ eB.hom)))).hom =
    (additiveMappedSplitBlockKernelIso F eA eB g m hm hzero).hom
  apply kernel.hom_ext
  simp only [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rw [← F.map_comp]
  simp [additiveMappedSplitBlockKernelIso]

end CategoryTheory.Limits
