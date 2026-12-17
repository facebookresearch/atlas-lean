/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitProjectionComplementImages
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegreeCoefficientCoordinates
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic

/-!
# A genuinely nonflat coefficient on nonzero split chains and homotopies

Let \(C=\operatorname{Mod}_{\mathbb Z}\), \(U=\mathbb Z\),
\(M=\mathbb Z^2\), and \(T=\mathbb Z/4\). The native functor
\(F(X)=X\otimes_{\mathbb Z}T\) sends the mono \(4:U\to U\) to zero on
the nonzero \(F(U)\). It is therefore not left exact on all original monos.

The integer-indexed complex \(K_n=M\) has only \(d_1(y,z)=(y,0)\) nonzero.
Two actual reverse maps \(h(y,z)=(y+z,0)\), \(h'(y,z)=(y,y)\) satisfy
\(dhd=d\) and give distinct native splittings. The original identity and
normalized projector are nonzero and distinct, with a nonzero native homotopy.
Their tensor images retain these properties. The earned coefficient maps on
the native homology projection, its kernel and complementary image remain
isomorphisms, and use the original maps. No exactness hypothesis on \(F\) is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex

namespace MathlibExtTest.NonflatTensorSplitProjection

private abbrev C := ModuleCat.{0} ℤ

/-- **The original tensor-unit module.** Let \(U=\mathbb Z\) in the native
category of integer modules with smallest-universe carriers.

Source: derived here. -/
abbrev U : C := ModuleCat.of ℤ ℤ

/-- **The original rank-two integer module.** Let \(M=\mathbb Z^2\), with
the native coordinatewise integer action.

Source: derived here. -/
abbrev M : C := ModuleCat.of ℤ (ℤ × ℤ)

/-- **The actual four-torsion tensor coefficient.** Let \(T=\mathbb Z/4\)
with its native integer module structure.

Source: derived here. -/
abbrev T : C := ModuleCat.of ℤ (ZMod 4)

/-- **The native nonflat right-tensor functor.** The actual additive functor
is \(F(X)=X\otimes_{\mathbb Z}T\), obtained from the existing native
monoidal right-tensor construction in \(C\).

Source: derived here. -/
abbrev F : C ⥤ C := tensorRight T

private def tensorUnitIso : F.obj U ≅ T := λ_ T

private theorem tensor_unit_id_ne_zero : (𝟙 (F.obj U) : F.obj U ⟶ F.obj U) ≠ 0 := by
  intro h
  have ht : (𝟙 T : T ⟶ T) = 0 := by
    calc
      _ = tensorUnitIso.inv ≫ tensorUnitIso.hom := tensorUnitIso.inv_hom_id.symm
      _ = tensorUnitIso.inv ≫ (𝟙 (F.obj U) ≫ tensorUnitIso.hom) := by
        rw [Category.id_comp]
      _ = 0 := by rw [h, zero_comp, comp_zero]
  have hx := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 4)) ht
  change (1 : ZMod 4) = 0 at hx
  exact (by decide : (1 : ZMod 4) ≠ 0) hx

private theorem tensor_four_zero : F.map (4 • (𝟙 U)) = 0 := by
  apply (cancel_mono tensorUnitIso.hom).mp
  apply (cancel_epi tensorUnitIso.inv).mp
  rw [F.map_nsmul, F.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Iso.inv_hom_id, zero_comp, comp_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (4 : ℕ) • x = 0
  rw [nsmul_eq_mul, show (4 : ZMod 4) = 0 by decide, zero_mul]

private theorem four_mono : Mono (4 • (𝟙 U)) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change (4 : ℕ) • x = (4 : ℕ) • y at h
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)) h

/-- **The actual tensor coefficient does not preserve the original mono.**
Multiplication by four is monic on \(U=\mathbb Z\), but its native tensor
image is zero on the nonzero \(F(U)\cong T\), hence not monic.
This is an explicit nonflat coefficient witness, not an exactness assumption.

Source: derived here. -/
theorem tensor_does_not_preserve_mono : Mono (4 • (𝟙 U)) ∧
    F.map (4 • (𝟙 U)) = 0 ∧ ¬ Mono (F.map (4 • (𝟙 U))) := by
  refine ⟨four_mono, tensor_four_zero, ?_⟩
  intro h
  letI := h
  apply tensor_unit_id_ne_zero
  apply (cancel_mono (F.map (4 • (𝟙 U)))).mp
  rw [tensor_four_zero, comp_zero, zero_comp]

/-- **The original first-coordinate inclusion.** The linear map
\(i:U\to M\) sends \(x\) to \((x,0)\).

Source: derived here. -/
def firstInclusion : U ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (x, 0)
    map_add' := by intro x y; apply Prod.ext <;> simp
    map_smul' := by intro r x; apply Prod.ext <;> simp }

/-- **The original first-coordinate projection.** The linear map
\(q:M\to U\) sends \((y,z)\) to \(y\).

Source: derived here. -/
def firstProjection : M ⟶ U := ModuleCat.ofHom
  { toFun := Prod.fst
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private theorem first_retract : firstInclusion ≫ firstProjection = 𝟙 U := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- **The actual nonzero rank-one differential.** On \(M\), let
\(D=q\) followed by \(i\), so \(D(y,z)=(y,0)\).

Source: derived here. -/
abbrev D : M ⟶ M := firstProjection ≫ firstInclusion

/-- **The first original reverse map.** The actual linear map on \(M\) is
\(h(y,z)=(y+z,0)\), a generalized inverse of \(D\).

Source: derived here. -/
def reverseA : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (x.1 + x.2, 0)
    map_add' := by intro x y; apply Prod.ext <;> simp [add_assoc, add_comm, add_left_comm]
    map_smul' := by intro r x; apply Prod.ext <;> simp [smul_add] }

/-- **The second original reverse map.** The actual linear map on \(M\) is
\(h'(y,z)=(y,y)\), another generalized inverse of the same \(D\).

Source: derived here. -/
def reverseB : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => (x.1, x.1)
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

private theorem reverseA_inverse : D ≫ reverseA ≫ D = D := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.1 + 0, 0) = (x.1, 0)
  apply Prod.ext <;> simp only [add_zero]

private theorem reverseB_inverse : D ≫ reverseB ≫ D = D := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> rfl

private def differential (n : ℤ) : M ⟶ M := if n = 0 then D else 0

private theorem differential_square (n : ℤ) : differential (n + 1) ≫ differential n = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [differential]
  · simp [differential, hn]

/-- **The actual integer-indexed split complex.** For every \(n\), set
\(K_n=M\), with only \(d_1=D\) nonzero. The native constructor uses the
original relation \(d_{n+1}d_n=0\).

Source: derived here. -/
def K : ChainComplex C ℤ :=
  ChainComplex.of (fun _ => M) differential differential_square

private def degreeReverseA (n : ℤ) : K.X n ⟶ K.X (n + 1) :=
  if n = 0 then reverseA else 0

private def degreeReverseB (n : ℤ) : K.X n ⟶ K.X (n + 1) :=
  if n = 0 then reverseB else 0

private theorem inverseA (n : ℤ) :
    K.d (n + 1) n = K.d (n + 1) n ≫ degreeReverseA n ≫ K.d (n + 1) n := by
  simp only [K, ChainComplex.of_d]
  by_cases hn : n = 0
  · subst n
    simpa only [differential, degreeReverseA, if_pos rfl] using reverseA_inverse.symm
  · simp [differential, degreeReverseA, hn]

private theorem inverseB (n : ℤ) :
    K.d (n + 1) n = K.d (n + 1) n ≫ degreeReverseB n ≫ K.d (n + 1) n := by
  simp only [K, ChainComplex.of_d]
  by_cases hn : n = 0
  · subst n
    simpa only [differential, degreeReverseB, if_pos rfl] using reverseB_inverse.symm
  · simp [differential, degreeReverseB, hn]

/-- **The first actual native splitting.** The original degree-one maps
\(h_n=h\) for \(n=0\) and zero otherwise, with their \(dhd=d\) identities,
give the existing native splitting of \(K\).

Source: derived here. -/
def splittingA : HomologicalComplex.Splitting K :=
  ChainComplex.splittingOfDegreeOneHom K degreeReverseA inverseA

/-- **The second actual native splitting.** The maps \(h'_n=h'\) for
\(n=0\) and zero otherwise give another existing native splitting of the
same original \(K\), with the same differential.

Source: derived here. -/
def splittingB : HomologicalComplex.Splitting K :=
  ChainComplex.splittingOfDegreeOneHom K degreeReverseB inverseB

/-- **The two original splitting components are distinct.** At degrees
\(0\to1\), the two native components are \(h,h'\). Their values at
\((0,1)\) have first coordinates \(1\) and \(0\).

Source: derived here. -/
theorem splitting_components_ne : splittingA.hom 0 1 ≠ splittingB.hom 0 1 := by
  rw [splittingA, splittingB, ChainComplex.splittingOfDegreeOneHom_hom_succ,
    ChainComplex.splittingOfDegreeOneHom_hom_succ]
  change reverseA ≠ reverseB
  intro h
  have hx := congrArg (fun f : M ⟶ M => (f.hom (0, 1)).1) h
  change (1 : ℤ) = 0 at hx
  exact (by decide : (1 : ℤ) ≠ 0) hx

private theorem D_ne_zero : D ≠ 0 := by
  intro h
  have hx := congrArg (fun f : M ⟶ M => (f.hom (1, 0)).1) h
  change (1 : ℤ) = 0 at hx
  exact (by decide : (1 : ℤ) ≠ 0) hx

private theorem tensor_D_ne_zero : F.map D ≠ 0 := by
  intro h
  apply tensor_unit_id_ne_zero
  have hi : F.map firstInclusion ≫ F.map D ≫ F.map firstProjection = 𝟙 (F.obj U) := by
    rw [← F.map_comp, ← F.map_comp]
    change F.map (firstInclusion ≫ (firstProjection ≫ firstInclusion) ≫ firstProjection) = _
    rw [← Category.assoc, ← Category.assoc, first_retract, Category.id_comp,
      first_retract, F.map_id]
  rw [← hi, h, zero_comp, comp_zero]

private theorem original_projector_ne_id : splittingA.normalizedHomologyProjector ≠ 𝟙 K := by
  intro h
  have hd := splittingA.d_normalizedHomologyProjectorComponent 1 0
  change K.d 1 0 ≫ splittingA.normalizedHomologyProjector.f 0 = 0 at hd
  rw [h, HomologicalComplex.id_f, Category.comp_id] at hd
  apply D_ne_zero
  simpa only [K, ChainComplex.of_d, differential, if_pos rfl] using hd

private theorem original_normalized_component_ne_zero : splittingA.normalize.hom 0 1 ≠ 0 := by
  intro h
  have hd := splittingA.normalize.d_h_d 1 0
  rw [h, zero_comp, comp_zero] at hd
  apply D_ne_zero
  simpa only [K, ChainComplex.of_d, differential, if_pos rfl] using hd.symm

private theorem mapped_projector_ne_id :
    (splittingA.map F).normalizedHomologyProjector ≠
      𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) := by
  intro h
  have hd := (splittingA.map F).d_normalizedHomologyProjectorComponent 1 0
  change F.map (K.d 1 0) ≫ (splittingA.map F).normalizedHomologyProjector.f 0 = 0 at hd
  rw [h, HomologicalComplex.id_f, Category.comp_id] at hd
  apply tensor_D_ne_zero
  simpa only [K, ChainComplex.of_d, differential, if_pos rfl] using hd

private theorem mapped_normalized_component_ne_zero :
    (splittingA.map F).normalize.hom 0 1 ≠ 0 := by
  intro h
  have hd := (splittingA.map F).normalize.d_h_d 1 0
  rw [h, zero_comp, comp_zero] at hd
  apply tensor_D_ne_zero
  simpa only [K, ChainComplex.of_d, differential, if_pos rfl] using hd.symm

private theorem original_projector_degree_two :
    splittingA.normalizedHomologyProjector.f 2 = 𝟙 M := by
  have hn : (ComplexShape.down ℤ).next 2 = 1 :=
    (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 2 1 from rfl)
  have hp : (ComplexShape.down ℤ).prev 2 = 3 :=
    (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel 3 2 from rfl)
  rw [HomologicalComplex.Splitting.normalizedHomologyProjector_f]
  simp [dNext, prevD, hn, hp, K, differential]

private theorem original_projector_ne_zero : splittingA.normalizedHomologyProjector ≠ 0 := by
  intro h
  have hh := congrArg (fun f : K ⟶ K => f.f 2) h
  rw [original_projector_degree_two] at hh
  have hx := congrArg (fun f : M ⟶ M => (f.hom (1, 0)).1) hh
  change (1 : ℤ) = 0 at hx
  exact (by decide : (1 : ℤ) ≠ 0) hx

private theorem mapped_projector_ne_zero :
    (splittingA.map F).normalizedHomologyProjector ≠ 0 := by
  intro h
  have hh := congrArg
    (fun f : (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K ⟶
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K => f.f 2) h
  rw [← HomologicalComplex.Splitting.normalizedHomologyProjector_map splittingA F] at hh
  change F.map (splittingA.normalizedHomologyProjector.f 2) = 0 at hh
  rw [original_projector_degree_two, F.map_id] at hh
  apply tensor_D_ne_zero
  calc
    F.map D = 𝟙 (F.obj M) ≫ F.map D := (Category.id_comp _).symm
    _ = 0 := by rw [hh, zero_comp]

/-- **Both original and tensor-image projectors are nonzero and nonidentity.**
For the actual integer complex \(K\), its native \(s\), and nonflat tensor
\(F\), the original projector and its image are nonzero and differ from
their identity maps. Degree two detects nonzero projectors; the original
rank-one differential detects their failure to be identity.

Source: derived here. -/
theorem nonzero_distinct_chain_projectors :
    splittingA.normalizedHomologyProjector ≠ 0 ∧
      (splittingA.map F).normalizedHomologyProjector ≠ 0 ∧
      splittingA.normalizedHomologyProjector ≠ 𝟙 K ∧
      (splittingA.map F).normalizedHomologyProjector ≠
        𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) :=
  ⟨original_projector_ne_zero, mapped_projector_ne_zero,
    original_projector_ne_id, mapped_projector_ne_id⟩

/-- **The original chain maps and homotopy are nontrivial.** For the actual
\(K,s\), the normalized projector differs from \(1_K\), and the original
native homotopy from identity to that projector has a nonzero \((0,1)\)
component. The generalized-inverse relation detects the nonzero differential.

Source: derived here. -/
theorem original_chain_homotopy_nontrivial :
    splittingA.normalizedHomologyProjector ≠ 𝟙 K ∧
      splittingA.homotopyIdNormalizedHomologyProjector.hom 0 1 ≠ 0 := by
  exact ⟨original_projector_ne_id, by
    rw [HomologicalComplex.Splitting.homotopyIdNormalizedHomologyProjector_hom]
    exact original_normalized_component_ne_zero⟩

/-- **The actual tensor images retain nontrivial chains and homotopy.** For
the nonflat native \(F\), the mapped normalized projector differs from
\(1_{FK}\), and the mapped native homotopy has a nonzero \((0,1)\)
component. The original split coordinate retract proves \(F(D)\ne0\).

Source: derived here. -/
theorem mapped_chain_homotopy_nontrivial :
    (splittingA.map F).normalizedHomologyProjector ≠
        𝟙 ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj K) ∧
      (splittingA.map F).homotopyIdNormalizedHomologyProjector.hom 0 1 ≠ 0 := by
  exact ⟨mapped_projector_ne_id, by
    rw [HomologicalComplex.Splitting.homotopyIdNormalizedHomologyProjector_hom]
    exact mapped_normalized_component_ne_zero⟩

/-- **The native coefficient complex iso is independent of the distinct splittings.**
For the displayed original \(K\), actual \(s,s'\), and nonflat \(F\),
the coefficient maps \(F(H^0K)\cong H^0(FK)\) are equal. The existing
canonical per-degree homology comparison proves the equality.

Source: derived here. -/
theorem native_coefficient_choices_equal :
    splittingA.nativeHomologyCoefficientComplexIso F =
      splittingB.nativeHomologyCoefficientComplexIso F :=
  HomologicalComplex.Splitting.nativeHomologyCoefficientComplexIso_eq splittingA splittingB F

/-- **The actual projection and inclusion coefficient squares commute.**
For the original \(K,s,F\), the canonical coefficient complex isomorphism
sends \(F(p_s)\) to \(p_{F(s)}\) and \(j_{F(s)}\) to \(F(j_s)\).
The coefficient is nonflat, and the maps are the original native splitting maps.

Source: derived here. -/
theorem native_projection_inclusion_squares :
    (F.mapHomologicalComplex (ComplexShape.down ℤ)).map splittingA.homologyProjection ≫
        (splittingA.nativeHomologyCoefficientComplexIso F).hom =
      (splittingA.map F).homologyProjection ∧
    (splittingA.nativeHomologyCoefficientComplexIso F).hom ≫
        (splittingA.map F).homologyInclusion =
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).map splittingA.homologyInclusion :=
  ⟨HomologicalComplex.Splitting.nativeHomologyCoefficientComplexIso_projection splittingA F,
    HomologicalComplex.Splitting.nativeHomologyCoefficientComplexIso_inclusion splittingA F⟩

/-- **The actual projection-kernel coefficient map preserves both inclusions.**
For the same nonflat \(F\), original \(K,s\), and their native kernels,
the constructed \(F(\ker p_s)\cong\ker p_{F(s)}\) and its inverse
preserve the original kernel inclusions in the category of complexes.

Source: derived here. -/
theorem native_kernel_inclusion_squares :
    (splittingA.nativeProjectionKernelCoefficientIso F).hom ≫
        kernel.ι (splittingA.map F).homologyProjection =
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).map
        (kernel.ι splittingA.homologyProjection) ∧
    (splittingA.nativeProjectionKernelCoefficientIso F).inv ≫
        (F.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (kernel.ι splittingA.homologyProjection) =
      kernel.ι (splittingA.map F).homologyProjection :=
  ⟨HomologicalComplex.Splitting.nativeProjectionKernelCoefficientIso_ι splittingA F,
    HomologicalComplex.Splitting.nativeProjectionKernelCoefficientIso_inv_ι splittingA F⟩

/-- **The actual complementary-image coefficient map preserves its inclusion.**
For the original \(K,s\) and nonflat \(F\), the constructed
\(F(\operatorname{im}b_s)\cong\operatorname{im}b_{F(s)}\) retains the
actual native image inclusion, with no global image-preservation premise.

Source: derived here. -/
theorem native_complement_image_square :
    (splittingA.nativeProjectionComplementCoefficientIso F).hom ≫
        image.ι (splittingA.map F).nativeProjectionComplement =
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).map
        (image.ι splittingA.nativeProjectionComplement) :=
  HomologicalComplex.Splitting.nativeProjectionComplementCoefficientIso_hom_ι splittingA F

/-- **The original finite boundary and homology coordinates remain actual coefficient maps.**
In degree zero of the displayed \(K\), the transported native degree
decomposition retains its original boundary retraction and homology projection
under the nonflat coefficient \(F\).

Source: derived here. -/
theorem finite_degree_coordinates :
    (splittingA.degreeKernelCokernelCoefficientIso F 0).hom ≫ biprod.fst ≫ biprod.fst =
      F.map (splittingA.cyclesRetraction 0 ≫ splittingA.boundaryKernelProjection 0) ≫
        (splittingA.homologyKernelCoefficientIso F 0).hom ∧
    (splittingA.degreeKernelCokernelCoefficientIso F 0).hom ≫ biprod.fst ≫ biprod.snd =
      F.map (splittingA.cyclesRetraction 0 ≫ K.homologyπ 0) :=
  ⟨HomologicalComplex.Splitting.degreeKernelCokernelCoefficientIso_boundary splittingA F 0,
    HomologicalComplex.Splitting.degreeKernelCokernelCoefficientIso_homology splittingA F 0⟩

end MathlibExtTest.NonflatTensorSplitProjection
