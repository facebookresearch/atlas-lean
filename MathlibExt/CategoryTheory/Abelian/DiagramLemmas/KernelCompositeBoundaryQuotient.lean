/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.CokernelCompShortExact

/-!
# Common-boundary kernel quotients

For composable maps `f` and `g`, let `κ : ker f → ker(f ≫ g)` and
`d : ker(f ≫ g) → ker g` be the kernel-composition maps. Exactness identifies
`coker κ` with `image d`. A boundary `b : W → ker f` gives a short exact sequence
`0 → coker b → coker(b ≫ κ) → coker κ → 0`.

The quotient comparison is an isomorphism if and only if the restricted map
`d` vanishes. The obstruction inclusion is natural in maps of composable arrows.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe u v

namespace CategoryTheory.KernelCompositeBoundaryQuotient

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The inclusion from the kernel of the first map to the kernel of the composite. -/
abbrev inclusion : kernel f ⟶ kernel (f ≫ g) :=
  kernel.map f (f ≫ g) (𝟙 X) g (by simp)

/-- The map from the composite kernel to the kernel of the second map. -/
abbrev connecting : kernel (f ≫ g) ⟶ kernel g :=
  kernel.map (f ≫ g) g f (𝟙 Z) (by simp)

@[reassoc (attr := simp)]
theorem inclusion_ι : inclusion f g ≫ kernel.ι (f ≫ g) = kernel.ι f := by
  simp only [inclusion, kernel.map, kernel.lift_ι, Category.comp_id]

@[reassoc (attr := simp)]
theorem connecting_ι : connecting f g ≫ kernel.ι g =
    kernel.ι (f ≫ g) ≫ f := by
  simp only [connecting, kernel.map, kernel.lift_ι]

/-- The kernel-valued map vanishes exactly when the first map vanishes on the composite kernel. -/
theorem connecting_eq_zero_iff :
    connecting f g = 0 ↔ kernel.ι (f ≫ g) ≫ f = 0 := by
  rw [← cancel_mono (kernel.ι g), connecting_ι, zero_comp]

instance inclusion_mono : Mono (inclusion f g) :=
  mono_of_mono_fac (inclusion_ι f g)

theorem inclusion_connecting : inclusion f g ≫ connecting f g = 0 := by
  exact (kernelCokernelCompSequence.snakeInput f g).L₀.zero

/-- The obstruction embeds in the kernel of the second map. -/
def obstructionInclusion : cokernel (inclusion f g) ⟶ kernel g :=
  cokernel.desc (inclusion f g) (connecting f g)
    (by exact inclusion_connecting f g)

@[reassoc (attr := simp)]
theorem π_obstructionInclusion :
    cokernel.π (inclusion f g) ≫ obstructionInclusion f g = connecting f g :=
  cokernel.π_desc _ _ _

instance obstructionInclusion_mono : Mono (obstructionInclusion f g) := by
  exact (kernelCokernelCompSequence.snakeInput f g).L₀_exact.mono_cokernelDesc

/-- The cokernel projection and obstruction inclusion form an epi-mono factorization. -/
def obstructionFactorisation : StrongEpiMonoFactorisation (connecting f g) where
  I := cokernel (inclusion f g)
  m := obstructionInclusion f g
  e := cokernel.π (inclusion f g)
  fac := by exact π_obstructionInclusion f g
  e_strong_epi := strongEpi_of_epi _

/-- The obstruction is isomorphic to the image of the restricted map. -/
def obstructionImageIso : cokernel (inclusion f g) ≅ image (connecting f g) :=
  IsImage.isoExt (obstructionFactorisation f g).toMonoIsImage
    (Image.isImage (connecting f g))

@[reassoc (attr := simp)]
theorem obstructionImageIso_hom_ι :
    (obstructionImageIso f g).hom ≫ image.ι (connecting f g) =
      obstructionInclusion f g :=
  IsImage.isoExt_hom_m _ _

@[reassoc (attr := simp)]
theorem π_obstructionImageIso :
    cokernel.π (inclusion f g) ≫ (obstructionImageIso f g).hom =
      factorThruImage (connecting f g) := by
  exact IsImage.e_isoExt_hom (obstructionFactorisation f g).toMonoIsImage
    (Image.isImage (connecting f g))

/-- The cokernel-composition short complex for the common boundary. -/
abbrev sequence {W : C} (b : W ⟶ kernel f) : ShortComplex C :=
  cokernelCompShortComplex b (inclusion f g)

theorem sequence_shortExact {W : C} (b : W ⟶ kernel f) :
    (sequence f g b).ShortExact :=
  cokernelCompShortComplex_shortExact b (inclusion f g)

@[reassoc (attr := simp)]
theorem sequence_π_f {W : C} (b : W ⟶ kernel f) :
    cokernel.π b ≫ (sequence f g b).f =
      inclusion f g ≫ cokernel.π (b ≫ inclusion f g) := by
  dsimp [sequence, cokernelCompShortComplex, kernelCokernelCompSequence]
  simp only [cokernel.map, cokernel.π_desc]

@[reassoc (attr := simp)]
theorem sequence_π_g {W : C} (b : W ⟶ kernel f) :
    cokernel.π (b ≫ inclusion f g) ≫ (sequence f g b).g =
      cokernel.π (inclusion f g) := by
  dsimp [sequence, cokernelCompShortComplex, kernelCokernelCompSequence]
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp]

@[reassoc]
theorem sequence_π_g_obstructionInclusion {W : C} (b : W ⟶ kernel f) :
    cokernel.π (b ≫ inclusion f g) ≫ (sequence f g b).g ≫
        obstructionInclusion f g = connecting f g := by
  rw [← Category.assoc, sequence_π_g, π_obstructionInclusion]

/-- The obstruction is zero if and only if the restricted map is zero. -/
theorem obstruction_isZero_iff :
    IsZero (cokernel (inclusion f g)) ↔ connecting f g = 0 := by
  constructor
  · intro h
    rw [← π_obstructionInclusion f g, h.eq_of_src (obstructionInclusion f g) 0,
      comp_zero]
  · intro h
    have hi : obstructionInclusion f g = 0 := by
      apply (cancel_epi (cokernel.π (inclusion f g))).1
      rw [π_obstructionInclusion, h, comp_zero]
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (obstructionInclusion f g)).1
    rw [hi, Category.id_comp, zero_comp]

/-- The quotient comparison is an isomorphism if and only if the restricted map is zero. -/
theorem sequence_f_isIso_iff {W : C} (b : W ⟶ kernel f) :
    IsIso (sequence f g b).f ↔ connecting f g = 0 :=
  (sequence_shortExact f g b).isIso_f_iff.trans (obstruction_isZero_iff f g)

/-- The quotient isomorphism induced by vanishing of the restricted map. -/
def quotientIsoOfConnectingZero {W : C} (b : W ⟶ kernel f)
    (h : connecting f g = 0) :
    cokernel b ≅ cokernel (b ≫ inclusion f g) := by
  letI : IsIso (sequence f g b).f := (sequence_f_isIso_iff f g b).2 h
  exact asIso (sequence f g b).f

@[reassoc (attr := simp)]
theorem quotientIsoOfConnectingZero_π {W : C} (b : W ⟶ kernel f)
    (h : connecting f g = 0) :
    cokernel.π b ≫ (quotientIsoOfConnectingZero f g b h).hom =
      inclusion f g ≫ cokernel.π (b ≫ inclusion f g) :=
  sequence_π_f f g b

section Naturality

variable {X' Y' Z' : C} (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')
  (hf : f ≫ y = x ≫ f') (hg : g ≫ z = y ≫ g')

theorem inclusion_naturality :
    inclusion f g ≫ kernel.map (f ≫ g) (f' ≫ g') x z
        (by rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]) =
      kernel.map f f' x y hf ≫ inclusion f' g' := by
  apply (cancel_mono (kernel.ι (f' ≫ g'))).1
  simp only [inclusion, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    Category.assoc, Category.comp_id, Category.id_comp]

theorem connecting_naturality :
    connecting f g ≫ kernel.map g g' y z hg =
      kernel.map (f ≫ g) (f' ≫ g') x z
          (by rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]) ≫
        connecting f' g' := by
  apply (cancel_mono (kernel.ι g')).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    connecting_ι, connecting_ι_assoc]
  simpa only [Category.assoc] using
    congrArg (fun a => kernel.ι (f ≫ g) ≫ a) hf

/-- Maps of composable arrows preserve the obstruction inclusions. -/
@[reassoc]
theorem obstructionInclusion_naturality :
    cokernel.map (inclusion f g) (inclusion f' g')
        (kernel.map f f' x y hf)
        (kernel.map (f ≫ g) (f' ≫ g') x z
          (by rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]))
        (inclusion_naturality f g f' g' x y z hf hg) ≫
      obstructionInclusion f' g' =
        obstructionInclusion f g ≫ kernel.map g g' y z hg := by
  apply (cancel_epi (cokernel.π (inclusion f g))).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    π_obstructionInclusion, π_obstructionInclusion_assoc]
  exact (connecting_naturality f g f' g' x y z hf hg).symm

end Naturality

end CategoryTheory.KernelCompositeBoundaryQuotient
