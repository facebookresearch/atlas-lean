/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Successive kernel grades in a quotient diagram

For composable maps `X → Y → Z`, the kernel of the first map is the
kernel of the map from the composite kernel to the second-map kernel.
Consequently the quotient of the two kernels embeds in the second-map
kernel. These are the first three arrows of the composable kernel-cokernel
sequence and describe successive grades without an epimorphism hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Filtration.KernelComposition

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

/-- The inclusion of the first kernel into the composite kernel. -/
def step (f : X ⟶ Y) (g : Y ⟶ Z) : kernel f ⟶ kernel (f ≫ g) :=
  (CategoryTheory.kernelCokernelCompSequence.snakeInput f g).L₀.f

@[reassoc]
theorem step_ι (f : X ⟶ Y) (g : Y ⟶ Z) :
    step f g ≫ kernel.ι (f ≫ g) = kernel.ι f := by
  change kernel.map f (f ≫ g) (𝟙 X) g (by simp) ≫ kernel.ι (f ≫ g) = kernel.ι f
  rw [kernel.map, kernel.lift_ι, Category.comp_id]

theorem step_mono (f : X ⟶ Y) (g : Y ⟶ Z) : Mono (step f g) :=
  mono_of_mono_fac (step_ι f g)

/-- The composite kernel maps to the kernel of the quotient transition. -/
def toTransitionKernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    kernel (f ≫ g) ⟶ kernel g :=
  (CategoryTheory.kernelCokernelCompSequence.snakeInput f g).L₀.g

@[reassoc]
theorem toTransitionKernel_ι (f : X ⟶ Y) (g : Y ⟶ Z) :
    toTransitionKernel f g ≫ kernel.ι g = kernel.ι (f ≫ g) ≫ f :=
  kernel.lift_ι _ _ _

@[reassoc]
theorem step_toTransitionKernel_zero (f : X ⟶ Y) (g : Y ⟶ Z) :
    step f g ≫ toTransitionKernel f g = 0 :=
  (CategoryTheory.kernelCokernelCompSequence.snakeInput f g).L₀.zero

/-- These are the two canonical maps between successive kernel pieces. -/
def sequence (f : X ⟶ Y) (g : Y ⟶ Z) : ShortComplex C :=
  (CategoryTheory.kernelCokernelCompSequence.snakeInput f g).L₀

theorem sequence_exact (f : X ⟶ Y) (g : Y ⟶ Z) : (sequence f g).Exact :=
  (CategoryTheory.kernelCokernelCompSequence.snakeInput f g).L₀_exact

/-- The first kernel has the universal property of the kernel of the transition-kernel map. -/
def stepIsKernel (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsLimit (KernelFork.ofι (step f g) (step_toTransitionKernel_zero f g)) := by
  letI : Mono (sequence f g).f := step_mono f g
  exact (sequence_exact f g).fIsKernel

/-- The successive kernel quotient maps into the transition kernel. -/
def gradedMap (f : X ⟶ Y) (g : Y ⟶ Z) : cokernel (step f g) ⟶ kernel g :=
  cokernel.desc (step f g) (toTransitionKernel f g) (step_toTransitionKernel_zero f g)

@[reassoc]
theorem gradedMap_π (f : X ⟶ Y) (g : Y ⟶ Z) :
    cokernel.π (step f g) ≫ gradedMap f g = toTransitionKernel f g :=
  cokernel.π_desc _ _ _

/-- Exactness earns monicity of the grade map without a quotient-surjectivity hypothesis. -/
theorem gradedMap_mono (f : X ⟶ Y) (g : Y ⟶ Z) : Mono (gradedMap f g) :=
  (sequence_exact f g).mono_cokernelDesc

end CategoryTheory.Filtration.KernelComposition
