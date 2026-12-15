/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Comparison kernels of cohomology extension sequences

A short exact sequence of homological complexes gives a short exact
sequence from the cokernel of the preceding homology map to homology of
its first complex and then to the kernel of the homology map in the following degree.
The connecting morphism and both characteristic equations are the
homology-sequence maps.

A morphism of the short exact sequences acts on all three
terms. The kernel of its first component maps monically into the kernel
of its middle component. Such comparison kernels are the additional
terms in Milnor and filtered spectral-sequence obstruction sequences.
All constructions work in an arbitrary abelian category, for any
complex shape and any pair of adjacent indices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.HomologySequence

namespace ComparisonKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

variable (S : ShortComplex (HomologicalComplex C c))

/-- The preceding cokernel term of the homology sequence. -/
def cokernelTerm (i : ι) : C := cokernel (HomologicalComplex.homologyMap S.g i)

/-- The homology-kernel term of the homology sequence. -/
def kernelTerm (j : ι) : C := kernel (HomologicalComplex.homologyMap S.g j)

/-- The connecting map descends to the preceding cokernel. -/
def connectingDesc (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernelTerm S i ⟶ S.X₁.homology j :=
  cokernel.desc _ (hS.δ i j hij) (hS.comp_δ i j hij)

@[reassoc]
theorem connectingDesc_π (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    cokernel.π (HomologicalComplex.homologyMap S.g i) ≫ connectingDesc S hS i j hij =
      hS.δ i j hij := cokernel.π_desc _ _ _

/-- Successive homology maps of the short complex compose to zero. -/
theorem homology_first_second_zero (j : ι) :
    HomologicalComplex.homologyMap S.f j ≫ HomologicalComplex.homologyMap S.g j = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero]

/-- The first-complex homology map lifts to the homology kernel. -/
def homologyKernelLift (j : ι) : S.X₁.homology j ⟶ kernelTerm S j :=
  kernel.lift _ (HomologicalComplex.homologyMap S.f j) (homology_first_second_zero S j)

@[reassoc]
theorem homologyKernelLift_ι (j : ι) :
    homologyKernelLift S j ≫ kernel.ι (HomologicalComplex.homologyMap S.g j) =
      HomologicalComplex.homologyMap S.f j := kernel.lift_ι _ _ _

/-- The descended connecting morphism followed by the homology-kernel lift is zero. -/
theorem connectingDesc_kernelLift_zero (hS : S.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    connectingDesc S hS i j hij ≫ homologyKernelLift S j = 0 := by
  dsimp only [connectingDesc, cokernelTerm, homologyKernelLift, kernelTerm]
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap S.g i))).1
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap S.g j))).1
  simp only [Category.assoc, cokernel.π_desc_assoc, kernel.lift_ι,
    comp_zero, zero_comp]
  exact hS.δ_comp i j hij

/-- The three terms of the compressed homology sequence. -/
def extensionSequence (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) : ShortComplex C :=
  ShortComplex.mk (connectingDesc S hS i j hij) (homologyKernelLift S j)
    (connectingDesc_kernelLift_zero S hS i j hij)

theorem extensionSequence_shortExact (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    (extensionSequence S hS i j hij).ShortExact := by
  let δ := hS.δ i j hij
  let g := HomologicalComplex.homologyMap S.f j
  let A := ShortComplex.mk (connectingDesc S hS i j hij) g (by
    dsimp only [connectingDesc, cokernelTerm]
    apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap S.g i))).1
    simp only [Category.assoc, cokernel.π_desc_assoc, comp_zero]
    exact hS.δ_comp i j hij)
  let B := ShortComplex.mk δ g (hS.δ_comp i j hij)
  let φ : B ⟶ A := ShortComplex.homMk
    (cokernel.π (HomologicalComplex.homologyMap S.g i)) (𝟙 _) (𝟙 _)
    (by
      change cokernel.π (HomologicalComplex.homologyMap S.g i) ≫
        connectingDesc S hS i j hij = δ ≫ 𝟙 _
      exact (connectingDesc_π S hS i j hij).trans (Category.comp_id δ).symm)
    (by simp only [A, B, Category.id_comp, Category.comp_id])
  letI : Epi φ.τ₁ := by change Epi (cokernel.π _); infer_instance
  letI : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  letI : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  have hA : A.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (hS.homology_exact₁ i j hij)
  let T := extensionSequence S hS i j hij
  let ψ : T ⟶ A := ShortComplex.homMk (𝟙 _) (𝟙 _)
    (kernel.ι (HomologicalComplex.homologyMap S.g j))
    (by simp only [T, extensionSequence, A, Category.id_comp, Category.comp_id])
    (by
      change 𝟙 _ ≫ g = homologyKernelLift S j ≫
        kernel.ι (HomologicalComplex.homologyMap S.g j)
      exact (Category.id_comp g).trans (homologyKernelLift_ι S j).symm)
  letI : Epi ψ.τ₁ := by change Epi (𝟙 _); infer_instance
  letI : IsIso ψ.τ₂ := by change IsIso (𝟙 _); infer_instance
  letI : Mono ψ.τ₃ := by change Mono (kernel.ι _); infer_instance
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2 hA
      mono_f := (hS.homology_exact₃ i j hij).mono_cokernelDesc
      epi_g := (hS.homology_exact₂ j).epi_kernelLift }

variable {S} {T : ShortComplex (HomologicalComplex C c)}

/-- The map on preceding cokernels induced by a map of short complexes. -/
def cokernelMap (φ : S ⟶ T) (i : ι) : cokernelTerm S i ⟶ cokernelTerm T i :=
  cokernel.map _ _ (HomologicalComplex.homologyMap φ.τ₂ i)
    (HomologicalComplex.homologyMap φ.τ₃ i) (by
      simpa only [HomologicalComplex.homologyMap_comp] using
        congrArg (fun f => HomologicalComplex.homologyMap f i) φ.comm₂₃.symm)

@[reassoc]
theorem cokernelMap_π (φ : S ⟶ T) (i : ι) :
    cokernel.π (HomologicalComplex.homologyMap S.g i) ≫ cokernelMap φ i =
      HomologicalComplex.homologyMap φ.τ₃ i ≫ cokernel.π (HomologicalComplex.homologyMap T.g i) :=
  cokernel.π_desc _ _ _

/-- The map on homology kernels. -/
def kernelMap (φ : S ⟶ T) (j : ι) : kernelTerm S j ⟶ kernelTerm T j :=
  kernel.map _ _ (HomologicalComplex.homologyMap φ.τ₂ j)
    (HomologicalComplex.homologyMap φ.τ₃ j) (by
      simpa only [HomologicalComplex.homologyMap_comp] using
        congrArg (fun f => HomologicalComplex.homologyMap f j) φ.comm₂₃.symm)

@[reassoc]
theorem kernelMap_ι (φ : S ⟶ T) (j : ι) :
    kernelMap φ j ≫ kernel.ι (HomologicalComplex.homologyMap T.g j) =
      kernel.ι (HomologicalComplex.homologyMap S.g j) ≫ HomologicalComplex.homologyMap φ.τ₂ j :=
  kernel.lift_ι _ _ _

@[simp]
theorem cokernelMap_id (S : ShortComplex (HomologicalComplex C c)) (i : ι) :
    cokernelMap (𝟙 S) i = 𝟙 (cokernelTerm S i) := by
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap S.g i))).1
  simp only [cokernelMap_π, ShortComplex.id_τ₃, HomologicalComplex.homologyMap_id,
    Category.id_comp, Category.comp_id]
  exact (Category.comp_id _).symm

@[simp]
theorem kernelMap_id (S : ShortComplex (HomologicalComplex C c)) (j : ι) :
    kernelMap (𝟙 S) j = 𝟙 (kernelTerm S j) := by
  dsimp only [kernelMap, kernelTerm]
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap S.g j))).1
  simp only [kernel.lift_ι, ShortComplex.id_τ₂, HomologicalComplex.homologyMap_id,
    Category.id_comp, Category.comp_id]

@[reassoc]
theorem cokernelMap_comp {U : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (ψ : T ⟶ U) (i : ι) :
    cokernelMap (φ ≫ ψ) i = cokernelMap φ i ≫ cokernelMap ψ i := by
  dsimp only [cokernelMap, cokernelTerm]
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap S.g i))).1
  simp only [Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc,
    ShortComplex.comp_τ₃, HomologicalComplex.homologyMap_comp]

@[reassoc]
theorem kernelMap_comp {U : ShortComplex (HomologicalComplex C c)}
    (φ : S ⟶ T) (ψ : T ⟶ U) (j : ι) :
    kernelMap (φ ≫ ψ) j = kernelMap φ j ≫ kernelMap ψ j := by
  dsimp only [kernelMap, kernelTerm]
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap U.g j))).1
  simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
    ShortComplex.comp_τ₂, HomologicalComplex.homologyMap_comp]

/-- Naturality is the connecting-map square, after cokernel descent. -/
@[reassoc]
theorem cokernelMap_connectingDesc (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    cokernelMap φ i ≫ connectingDesc T hT i j hij =
      connectingDesc S hS i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ j := by
  dsimp only [cokernelMap, connectingDesc, cokernelTerm]
  apply (cancel_epi (cokernel.π (HomologicalComplex.homologyMap S.g i))).1
  simp only [Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc]
  exact (HomologicalComplex.HomologySequence.δ_naturality φ hS hT i j hij).symm

@[reassoc]
theorem homologyKernelLift_kernelMap (φ : S ⟶ T) (j : ι) :
    homologyKernelLift S j ≫ kernelMap φ j =
      HomologicalComplex.homologyMap φ.τ₁ j ≫ homologyKernelLift T j := by
  dsimp only [homologyKernelLift, kernelMap, kernelTerm]
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap T.g j))).1
  simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun f => HomologicalComplex.homologyMap f j) φ.comm₁₂.symm

/-- A morphism of short exact sequences acts on the compressed extension. -/
def extensionSequenceMap (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extensionSequence S hS i j hij ⟶ extensionSequence T hT i j hij :=
  ShortComplex.homMk (cokernelMap φ i) (HomologicalComplex.homologyMap φ.τ₁ j) (kernelMap φ j)
    (cokernelMap_connectingDesc φ hS hT i j hij)
    (homologyKernelLift_kernelMap φ j).symm

/-- The additional comparison term is the kernel of the preceding cokernel map. -/
def extraKernel (φ : S ⟶ T) (i : ι) : C := kernel (cokernelMap φ i)

/-- The extra kernel is read in homology of the first complex of the source sequence. -/
def extraKernelReader (φ : S ⟶ T) (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j) :
    extraKernel φ i ⟶ S.X₁.homology j :=
  kernel.ι (cokernelMap φ i) ≫ connectingDesc S hS i j hij

@[reassoc]
theorem extraKernelReader_comparison_zero (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extraKernelReader φ hS i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ j = 0 := by
  change (kernel.ι (cokernelMap φ i) ≫ connectingDesc S hS i j hij) ≫
    HomologicalComplex.homologyMap φ.τ₁ j = 0
  calc
    _ = kernel.ι (cokernelMap φ i) ≫
        (connectingDesc S hS i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ j) :=
      Category.assoc _ _ _
    _ = kernel.ι (cokernelMap φ i) ≫
        (cokernelMap φ i ≫ connectingDesc T hT i j hij) :=
      congrArg (fun f : cokernelTerm S i ⟶ T.X₁.homology j =>
        kernel.ι (cokernelMap φ i) ≫ f) (cokernelMap_connectingDesc φ hS hT i j hij).symm
    _ = (kernel.ι (cokernelMap φ i) ≫ cokernelMap φ i) ≫
        connectingDesc T hT i j hij := (Category.assoc _ _ _).symm
    _ = 0 ≫ connectingDesc T hT i j hij :=
      congrArg (fun f : kernel (cokernelMap φ i) ⟶ cokernelTerm T i =>
        f ≫ connectingDesc T hT i j hij) (kernel.condition (cokernelMap φ i))
    _ = 0 := zero_comp

theorem extraKernelReader_mono (φ : S ⟶ T) (hS : S.ShortExact)
    (i j : ι) (hij : c.Rel i j) : Mono (extraKernelReader φ hS i j hij) := by
  letI : Mono (connectingDesc S hS i j hij) := (extensionSequence_shortExact S hS i j hij).mono_f
  change Mono (kernel.ι (cokernelMap φ i) ≫ connectingDesc S hS i j hij)
  infer_instance

/-- For a morphism between short exact sequences of complexes and adjacent homology degrees,
the preceding-cokernel comparison kernel maps to the first-complex homology comparison kernel. -/
def extraKernelToHomologyKernel (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extraKernel φ i ⟶ kernel (HomologicalComplex.homologyMap φ.τ₁ j) :=
  kernel.lift _ (extraKernelReader φ hS i j hij) (extraKernelReader_comparison_zero φ hS hT i j hij)

@[reassoc]
theorem extraKernelToHomologyKernel_ι (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) :
    extraKernelToHomologyKernel φ hS hT i j hij ≫ kernel.ι (HomologicalComplex.homologyMap φ.τ₁ j) =
      extraKernelReader φ hS i j hij := kernel.lift_ι _ _ _

theorem extraKernelToHomologyKernel_mono (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (i j : ι) (hij : c.Rel i j) : Mono (extraKernelToHomologyKernel φ hS hT i j hij) := by
  letI : Mono (extraKernelReader φ hS i j hij) := extraKernelReader_mono φ hS i j hij
  constructor
  intro Z f g hfg
  apply (cancel_mono (extraKernelReader φ hS i j hij)).1
  calc
    f ≫ extraKernelReader φ hS i j hij =
        (f ≫ extraKernelToHomologyKernel φ hS hT i j hij) ≫
          kernel.ι (HomologicalComplex.homologyMap φ.τ₁ j) := by
      rw [Category.assoc, extraKernelToHomologyKernel_ι]
    _ = (g ≫ extraKernelToHomologyKernel φ hS hT i j hij) ≫
        kernel.ι (HomologicalComplex.homologyMap φ.τ₁ j) := by rw [hfg]
    _ = g ≫ extraKernelReader φ hS i j hij := by
      rw [Category.assoc, extraKernelToHomologyKernel_ι]

end ComparisonKernel

end HomologicalComplex.HomologySequence
