/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Linear.AffineIntertwining

/-!
# Native generalized eigen-kernels and affine transport

The generalized eigen-kernel at exponent `n` is the native categorical kernel of the
shifted endomorphism power. An affine intertwiner induces its map by `kernel.map`: the
source-side arrow is the actual morphism, and the second arrow is its multiple by `c ^ n`.
The inclusion equation characterizes the map and proves identity and composition.
-/

@[expose] public section
noncomputable section

universe u v w

namespace CategoryTheory.Linear

open CategoryTheory.Limits

variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear R C] [HasKernels C]
  {X Y Z : C}

/-- Transport between kernels of powers, using the native map of kernels. -/
def powerKernelMap (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (n : ℕ) :
    kernel (TX ^ n).asHom ⟶ kernel (TY ^ n).asHom :=
  kernel.map (TX ^ n).asHom (TY ^ n).asHom φ (c ^ n • φ)
    (by simpa only [comp_smul] using
      (comp_pow_of_scaled_intertwining φ TX TY c h n).symm)

/-- The map is the unique native kernel lift of the actual composite with `φ`. -/
@[reassoc (attr := simp)]
theorem powerKernelMap_ι (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (n : ℕ) :
    powerKernelMap φ TX TY c h n ≫ kernel.ι (TY ^ n).asHom =
      kernel.ι (TX ^ n).asHom ≫ φ := by
  simp only [powerKernelMap, kernel.map, kernel.lift_ι]

/-- The inclusion equation determines every transport map uniquely. -/
theorem powerKernelMap_unique (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (n : ℕ)
    (f : kernel (TX ^ n).asHom ⟶ kernel (TY ^ n).asHom)
    (hf : f ≫ kernel.ι (TY ^ n).asHom = kernel.ι (TX ^ n).asHom ≫ φ) :
    f = powerKernelMap φ TX TY c h n := by
  apply (cancel_mono (kernel.ι (TY ^ n).asHom)).1
  rw [powerKernelMap_ι, hf]

/-- Identity transport retains the native kernel object. -/
@[simp]
theorem powerKernelMap_id (T : End X) (n : ℕ) :
    powerKernelMap (𝟙 X) T T (1 : R) (by simp) n = 𝟙 _ := by
  apply (cancel_mono (kernel.ι (T ^ n).asHom)).1
  simp

/-- The zero morphism induces the zero native kernel map. -/
@[simp]
theorem powerKernelMap_zero (TX : End X) (TY : End Y) (c : R) (n : ℕ) :
    powerKernelMap (0 : X ⟶ Y) TX TY c (by simp) n = 0 := by
  apply (cancel_mono (kernel.ι (TY ^ n).asHom)).1
  simp

/-- Kernel transport composes through the actual composite intertwiner. -/
theorem powerKernelMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (TX : End X) (TY : End Y) (TZ : End Z) (c₁ c₂ : R)
    (hφ : φ ≫ TY.asHom = c₁ • (TX.asHom ≫ φ))
    (hψ : ψ ≫ TZ.asHom = c₂ • (TY.asHom ≫ ψ)) (n : ℕ) :
    powerKernelMap φ TX TY c₁ hφ n ≫ powerKernelMap ψ TY TZ c₂ hψ n =
      powerKernelMap (φ ≫ ψ) TX TZ (c₂ * c₁) (by
        calc
          (φ ≫ ψ) ≫ TZ.asHom = φ ≫ (ψ ≫ TZ.asHom) := Category.assoc _ _ _
          _ = φ ≫ (c₂ • (TY.asHom ≫ ψ)) := by rw [hψ]
          _ = c₂ • ((φ ≫ TY.asHom) ≫ ψ) := by simp only [comp_smul, Category.assoc]
          _ = c₂ • ((c₁ • (TX.asHom ≫ φ)) ≫ ψ) := by rw [hφ]
          _ = (c₂ * c₁) • (TX.asHom ≫ (φ ≫ ψ)) := by
            simp only [smul_comp, smul_smul, Category.assoc]) n := by
  apply (cancel_mono (kernel.ι (TZ ^ n).asHom)).1
  simp only [Category.assoc, powerKernelMap_ι, powerKernelMap_ι_assoc]

/-- Transport preserves monomorphisms without an invertibility condition on the scalar. -/
instance powerKernelMap_mono (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (n : ℕ) [Mono φ] :
    Mono (powerKernelMap φ TX TY c h n) := by
  dsimp only [powerKernelMap, kernel.map]
  infer_instance

/-- The generalized eigen-kernel uses the native categorical kernel, with no new encoding. -/
abbrev generalizedEigenKernel (T : End X) (r : R) (n : ℕ) : C :=
  kernel ((T - r • 1) ^ n).asHom

/-- The actual affine intertwiner maps eigenvalue `r` to eigenvalue `c * r + d`. -/
def AffineIntertwines.kernelMap {φ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (h : AffineIntertwines φ TX TY c d) (r : R) (n : ℕ) :
    generalizedEigenKernel TX r n ⟶ generalizedEigenKernel TY (c * r + d) n :=
  powerKernelMap φ (TX - r • 1) (TY - (c * r + d) • 1) c (h.shift r) n

/-- Affine kernel transport has exactly the original morphism on the ambient objects. -/
@[reassoc (attr := simp)]
theorem AffineIntertwines.kernelMap_ι {φ : X ⟶ Y} {TX : End X} {TY : End Y} {c d : R}
    (h : AffineIntertwines φ TX TY c d) (r : R) (n : ℕ) :
    h.kernelMap r n ≫ kernel.ι ((TY - (c * r + d) • 1) ^ n).asHom =
      kernel.ι ((TX - r • 1) ^ n).asHom ≫ φ :=
  powerKernelMap_ι _ _ _ _ _ _

/-- Affine transport composes with the scalar affine functions in their actual order. -/
theorem AffineIntertwines.kernelMap_comp {φ : X ⟶ Y} {ψ : Y ⟶ Z}
    {TX : End X} {TY : End Y} {TZ : End Z} {c₁ d₁ c₂ d₂ : R}
    (hφ : AffineIntertwines φ TX TY c₁ d₁)
    (hψ : AffineIntertwines ψ TY TZ c₂ d₂) (r : R) (n : ℕ) :
    hφ.kernelMap r n ≫ hψ.kernelMap (c₁ * r + d₁) n =
      (hφ.comp hψ).kernelMap r n ≫
        (kernelIsoOfEq (congrArg (fun s : R => ((TZ - s • 1) ^ n).asHom)
          (show (c₂ * c₁) * r + (c₂ * d₁ + d₂) = c₂ * (c₁ * r + d₁) + d₂ by
            simp only [mul_add, mul_assoc, add_assoc]))).hom := by
  apply (cancel_mono (kernel.ι ((TZ - (c₂ * (c₁ * r + d₁) + d₂) • 1) ^ n).asHom)).1
  simp only [Category.assoc, kernelIsoOfEq_hom_comp_ι,
    AffineIntertwines.kernelMap_ι, AffineIntertwines.kernelMap_ι_assoc]

/-- Pure scaling transports the eigenvalue by multiplication, including `c = 0`. -/
def scaledEigenKernelMap (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (r : R) (n : ℕ) :
    generalizedEigenKernel TX r n ⟶ generalizedEigenKernel TY (c * r) n :=
  powerKernelMap φ (TX - r • 1) (TY - (c * r) • 1) c
    (by simpa using shifted_pow_of_scaled_intertwining φ TX TY c h r 1) n

/-- The scaled transport retains the same actual inclusion composite. -/
@[reassoc (attr := simp)]
theorem scaledEigenKernelMap_ι (φ : X ⟶ Y) (TX : End X) (TY : End Y) (c : R)
    (h : φ ≫ TY.asHom = c • (TX.asHom ≫ φ)) (r : R) (n : ℕ) :
    scaledEigenKernelMap φ TX TY c h r n ≫ kernel.ι ((TY - (c * r) • 1) ^ n).asHom =
      kernel.ι ((TX - r • 1) ^ n).asHom ≫ φ :=
  powerKernelMap_ι _ _ _ _ _ _

end CategoryTheory.Linear
