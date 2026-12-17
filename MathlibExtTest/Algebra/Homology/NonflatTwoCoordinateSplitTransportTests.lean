/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatModFourCentralizerTransportTests

/-!
# Nonzero split-projector and noncommuting matrix transport under nonflat tensoring

Use the actual native functor \(F=(\mathbb Z/4)\otimes_{\mathbb Z}-\) and the
original retract \(\mathbb Z\triangleleft\mathbb Z^2\) given by first-coordinate
inclusion and projection. Its projector is the matrix \(E_{11}\). The first
and second coordinate inclusions are respectively fixed and annihilated,
and both remain nonzero after applying \(F\).

The original operators \(E_{12}\) and \(E_{21}\) have ordered products
\(E_{12}E_{21}=E_{11}\) and \(E_{21}E_{12}=E_{22}\). Their mapped products
are still distinct, detected by the mapped original first-coordinate arrow.
These are actual tensor-module maps, with the existing native endomorphism
multiplication convention. No abstract tensor comparison or matrix model
isomorphism is assumed, and flatness has already been disproved for this \(F\).

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.Limits.WeightedKernel
open NonflatModFourCentralizerTransport

namespace NonflatTwoCoordinateSplitTransport

abbrev V : C := ModuleCat.of ℤ (ℤ × ℤ)

/-- **The first original coordinate inclusion.**
The arrow \(i_1:\mathbb Z\to\mathbb Z^2\) sends \(x\) to \((x,0)\).

Source: derived here. -/
def firstInclusion : U ⟶ V :=
  ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod (0 : ℤ →ₗ[ℤ] ℤ))

/-- **The second original coordinate inclusion.**
The arrow \(i_2:\mathbb Z\to\mathbb Z^2\) sends \(x\) to \((0,x)\).

Source: derived here. -/
def secondInclusion : U ⟶ V :=
  ModuleCat.ofHom ((0 : ℤ →ₗ[ℤ] ℤ).prod (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- **The first original coordinate projection.**
The arrow \(t_1:\mathbb Z^2\to\mathbb Z\) sends \((x,y)\) to \(x\).

Source: derived here. -/
def firstProjection : V ⟶ U := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

/-- **The second original coordinate projection.**
The arrow \(t_2:\mathbb Z^2\to\mathbb Z\) sends \((x,y)\) to \(y\).

Source: derived here. -/
def secondProjection : V ⟶ U := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

/-- **The actual first-coordinate split is a native retract.**
The original maps satisfy \(i_1\gg t_1=1_{\mathbb Z}\).

Source: derived here. -/
def firstRetract : Retract U V where
  i := firstInclusion
  r := firstProjection
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The actual second-coordinate split is a native retract.**
The original maps satisfy \(i_2\gg t_2=1_{\mathbb Z}\).

Source: derived here. -/
def secondRetract : Retract U V where
  i := secondInclusion
  r := secondProjection
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The first projector is the canonical original retract projector.**
On \(\mathbb Z^2\), it sends \((x,y)\) to \((x,0)\), the matrix \(E_{11}\).

Source: derived here. -/
abbrev firstProjector : End V := retractEndProjector firstRetract

/-- **The second projector is the canonical original retract projector.**
On \(\mathbb Z^2\), it sends \((x,y)\) to \((0,y)\), the matrix \(E_{22}\).

Source: derived here. -/
abbrev secondProjector : End V := retractEndProjector secondRetract

/-- **The original first-coordinate arrow is fixed by the original projector.**
The equation is \(i_1\gg E_{11}=i_1\), in the actual hom group.

Source: derived here. -/
theorem firstInclusion_fixed : firstInclusion ∈ CentralizerHom.fixed firstProjector := by
  apply (CentralizerHom.mem_retract_fixed_iff firstRetract firstInclusion).mpr
  exact ⟨𝟙 U, Category.id_comp _⟩

/-- **The original second-coordinate arrow is killed by the first projector.**
The equation is \(i_2\gg E_{11}=0\).

Source: derived here. -/
theorem secondInclusion_annihilated :
    secondInclusion ∈ CentralizerHom.annihilated firstProjector := by
  change secondInclusion ≫ firstProjector.asHom = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The original first-coordinate arrow is killed by the second projector.**
The equation is \(i_1\gg E_{22}=0\), with the same original coordinate maps.

Source: derived here. -/
theorem firstInclusion_second_zero : firstInclusion ≫ secondProjector.asHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The actual tensor unit is nonzero.**
The tensor \(1\otimes1\in F(\mathbb Z)\) has native unitor value
\(1\in\mathbb Z/4\), so it is nonzero.

Source: derived here. -/
theorem tensorUnit_ne_zero : ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ) : tensorF.obj U) ≠ 0 := by
  intro h
  have hv := congrArg (ρ_ T).hom.hom h
  rw [LinearMap.map_zero] at hv
  change (ρ_ T).hom ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ)) = 0 at hv
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply, one_smul] at hv
  exact one_ne_zero hv

private theorem mapped_inclusion_nonzero (r : Retract U V) : tensorF.map r.i ≠ 0 := by
  intro h
  have hr := (r.map tensorF).retract
  change tensorF.map r.i ≫ tensorF.map r.r = 𝟙 (tensorF.obj U) at hr
  rw [h, Limits.zero_comp] at hr
  have hv := congrArg (fun f : tensorF.obj U ⟶ tensorF.obj U =>
    f ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ))) hr.symm
  change ((1 : ZMod 4) ⊗ₜ[ℤ] (1 : ℤ) : tensorF.obj U) = 0 at hv
  exact tensorUnit_ne_zero hv

/-- **The actual mapped first-coordinate arrow is nonzero and fixed.**
Nonflat tensoring preserves its original split retraction, and transports
its fixed-arrow equation to the actual mapped projector.

Source: derived here. -/
theorem mapped_first_nonzero_fixed :
    tensorF.map firstInclusion ≠ 0 ∧
      tensorF.map firstInclusion ∈
        CentralizerHom.fixed (tensorF.mapEndRingHom V firstProjector) :=
  ⟨mapped_inclusion_nonzero firstRetract,
    CentralizerHom.map_mem_fixed firstProjector tensorF firstInclusion firstInclusion_fixed⟩

/-- **The actual mapped second-coordinate arrow is nonzero and annihilated.**
Its original split retraction gives nonvanishing after tensoring, and
the original first-projector zero equation is transported by the actual functor.

Source: derived here. -/
theorem mapped_second_nonzero_annihilated :
    tensorF.map secondInclusion ≠ 0 ∧
      tensorF.map secondInclusion ∈
        CentralizerHom.annihilated (tensorF.mapEndRingHom V firstProjector) :=
  ⟨mapped_inclusion_nonzero secondRetract,
    CentralizerHom.map_mem_annihilated firstProjector tensorF secondInclusion
      secondInclusion_annihilated⟩

/-- **The second projector is an actual original centralizer coefficient.**
The coordinate projectors \(E_{11},E_{22}\) commute, so \(E_{22}\) belongs
to the original coefficient ring \(C(E_{11})\).

Source: derived here. -/
def stableCoefficient : Subring.centralizer ({firstProjector} : Set (End V)) :=
  ⟨secondProjector, by
    rw [Subring.mem_centralizer_iff]
    intro a ha
    obtain rfl : a = firstProjector := Set.mem_singleton_iff.mp ha
    apply End.homEquiv.injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl⟩

/-- **The transported centralizer coefficient fixes the actual nonzero kernel arrow.**
The coefficient \(F_*(E_{22})\in C(F(E_{11}))\) acts on the mapped original
second-coordinate arrow by native postcomposition and fixes it.

Source: derived here. -/
theorem mapped_stable_coefficient_fixes :
    tensorF.mapCentralizer firstProjector stableCoefficient •
        tensorF.map secondInclusion = tensorF.map secondInclusion := by
  change tensorF.map secondInclusion ≫ tensorF.map secondProjector.asHom =
    tensorF.map secondInclusion
  rw [← tensorF.map_comp]
  apply congrArg tensorF.map
  apply (CentralizerHom.mem_retract_fixed_iff secondRetract secondInclusion).mpr
  exact ⟨𝟙 U, Category.id_comp _⟩

/-- **The actual transported stable coefficient is not the identity.**
Its ambient endomorphism kills the nonzero mapped first-coordinate arrow,
so the stable centralizer coefficient is genuinely nonidentity after tensoring.

Source: derived here. -/
theorem mapped_stable_coefficient_ne_one :
    (tensorF.mapCentralizer firstProjector stableCoefficient : End (tensorF.obj V)) ≠ 1 := by
  intro h
  have hz : tensorF.map firstInclusion ≫
      (tensorF.mapEndRingHom V secondProjector).asHom = 0 := by
    change tensorF.map firstInclusion ≫ tensorF.map secondProjector.asHom = 0
    rw [← tensorF.map_comp, firstInclusion_second_zero, tensorF.map_zero]
  change tensorF.mapEndRingHom V secondProjector = 1 at h
  rw [h] at hz
  change tensorF.map firstInclusion ≫ 𝟙 (tensorF.obj V) = 0 at hz
  rw [Category.comp_id] at hz
  exact mapped_first_nonzero_fixed.1 hz

/-- **The first off-diagonal operator has its original matrix arrow.**
The arrow \(E_{12}=t_2\gg i_1\) sends \((x,y)\) to \((y,0)\).

Source: derived here. -/
def matrix12 : End V := End.of (secondProjection ≫ firstInclusion)

/-- **The second off-diagonal operator has its original matrix arrow.**
The arrow \(E_{21}=t_1\gg i_2\) sends \((x,y)\) to \((0,x)\).

Source: derived here. -/
def matrix21 : End V := End.of (firstProjection ≫ secondInclusion)

/-- **The first ordered matrix product is the actual first projector.**
With native \(\operatorname{End}\) multiplication, \(E_{12}E_{21}=E_{11}\).

Source: derived here. -/
theorem matrix12_matrix21 : matrix12 * matrix21 = firstProjector := by
  apply End.homEquiv.injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The reverse ordered matrix product is the actual second projector.**
With the same native multiplication, \(E_{21}E_{12}=E_{22}\).

Source: derived here. -/
theorem matrix21_matrix12 : matrix21 * matrix12 = secondProjector := by
  apply End.homEquiv.injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The two actual tensor projectors remain distinct.**
The mapped first-coordinate arrow is fixed by the first projector and
killed by the second; its actual nonvanishing distinguishes the projectors.

Source: derived here. -/
theorem mapped_projectors_distinct :
    tensorF.mapEndRingHom V firstProjector ≠
      tensorF.mapEndRingHom V secondProjector := by
  intro h
  have hf : tensorF.map firstInclusion ≫
      (tensorF.mapEndRingHom V firstProjector).asHom = tensorF.map firstInclusion :=
    mapped_first_nonzero_fixed.2
  have hz : tensorF.map firstInclusion ≫
      (tensorF.mapEndRingHom V secondProjector).asHom = 0 := by
    change tensorF.map firstInclusion ≫ tensorF.map secondProjector.asHom = 0
    rw [← tensorF.map_comp, firstInclusion_second_zero, tensorF.map_zero]
  rw [h, hz] at hf
  exact mapped_first_nonzero_fixed.1 hf.symm

/-- **The two actual mapped off-diagonal operators still do not commute.**
Their ordered products are the distinct actual tensor images of \(E_{11}\)
and \(E_{22}\). No abstract matrix or tensor-model isomorphism is an input.

Source: derived here. -/
theorem mapped_matrices_noncommute :
    tensorF.mapEndRingHom V matrix12 * tensorF.mapEndRingHom V matrix21 ≠
      tensorF.mapEndRingHom V matrix21 * tensorF.mapEndRingHom V matrix12 := by
  rw [← map_mul, ← map_mul, matrix12_matrix21, matrix21_matrix12]
  exact mapped_projectors_distinct

end NonflatTwoCoordinateSplitTransport
