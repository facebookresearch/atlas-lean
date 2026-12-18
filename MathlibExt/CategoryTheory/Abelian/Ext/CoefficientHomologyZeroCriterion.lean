/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentation
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Actual module-zero and lifting criteria for coefficient homology

The object-zero criterion is proved from the earned cycle-class surjection.
It identifies zero homology with actual cycle-boundary lifting, the original
kernel/cokernel composite, and injectivity of the actual cokernel descent.
None of these equivalences asserts that the coefficient functor preserves an
original exact sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Actual coefficient homology is zero exactly when every original cycle class is zero.**
For ring `A`, original coefficient complex `S`, source `r`, and degree `m`,
\(H(Q_r^m(S))=0\) iff every actual \(z\in Z_r^m(S)\) has zero native class.

Source: native module object-zero criterion and the earned actual cycle-class surjection.
-/
theorem coefficientHomology_zero_iff_all_cycle_classes :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      ∀ z : coefficientCycles r S m, (coefficientCycleClass r S m).hom z = 0 := by
  constructor
  · intro h
    letI := (ModuleCat.isZero_iff_subsingleton
      (M := (coefficientHomologyFunctor r m).obj S)).mp h
    intro z
    exact Subsingleton.elim _ _
  · intro hz
    apply (ModuleCat.isZero_iff_subsingleton
      (M := (coefficientHomologyFunctor r m).obj S)).mpr
    have heach : ∀ h : (coefficientHomologyFunctor r m).obj S, h = 0 := by
      intro h
      obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective r S m h
      exact hz z
    exact ⟨fun x y => (heach x).trans (heach y).symm⟩

/-- **Actual coefficient homology is zero exactly when every original cycle is a boundary.**
For original `S,r,m`, the criterion is
\(H(Q_r^m(S))=0\iff Z_r^m(S)\subseteq B_r^m(S)\), with the actual corestricted range.

Source: the earned cycle-class zero criterion and actual class surjectivity.
-/
theorem coefficientHomology_zero_iff_cycles_boundary :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      ∀ z : coefficientCycles r S m, z ∈ coefficientBoundaries r S m := by
  rw [coefficientHomology_zero_iff_all_cycle_classes]
  exact forall_congr' (fun z => coefficientCycleClass_zero_iff r S m z)

/-- **Actual coefficient homology is zero exactly when its native module complex is exact.**
For original `S,r,m`, the exactness is that of the actual two module-valued quotient
maps. It is not inherited from exactness of the original coefficient diagram complex.

Source: native short-complex exactness and its actual homology object.
-/
theorem coefficientHomology_zero_iff_nativeExact :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      (S.map (coefficientFunctor r m)).Exact :=
  (S.map (coefficientFunctor r m)).exact_iff_isZero_homology.symm

/-- **Actual zero homology is equivalent to lifting every killed middle module vector.**
For original `S,r,m`, every `z:Q_r^m(S.X₂)` with `Q_r^m(S.g)(z)=0` must have
an actual `x:Q_r^m(S.X₁)` with `Q_r^m(S.f)(x)=z`.

Source: native module exactness applied to the actual mapped coefficient complex.
-/
theorem coefficientHomology_zero_iff_lift :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      ∀ (z : coefficientObject r S.X₂ m), (coefficientMap r S.g m).hom z = 0 →
        ∃ x : coefficientObject r S.X₁ m, (coefficientMap r S.f m).hom x = z :=
  (coefficientHomology_zero_iff_nativeExact r S m).trans
    (S.map (coefficientFunctor r m)).moduleCat_exact_iff

/-- **Actual zero coefficient homology is detected by its native kernel/cokernel composite.**
For original `S,r,m`, the criterion is
\(\ker Q(S.g)\hookrightarrow Q(S.X₂)\twoheadrightarrow\operatorname{coker}Q(S.f)=0\).

Source: the native exactness criterion retaining the actual kernel and cokernel maps.
-/
theorem coefficientHomology_zero_iff_kernel_cokernel :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      kernel.ι (coefficientMap r S.g m) ≫ cokernel.π (coefficientMap r S.f m) = 0 :=
  (coefficientHomology_zero_iff_nativeExact r S m).trans
    (S.map (coefficientFunctor r m)).exact_iff_kernel_ι_comp_cokernel_π_zero

/-- **Actual zero coefficient homology is detected by monicity of the original cokernel descent.**
For original `S,r,m`, \(H(Q_r^m(S))=0\iff\operatorname{Mono}(d_S)\), where
`d_S` is the actual native descent of the second map from the first-map cokernel.

Source: the earned original descent and native exactness-to-monicity criterion.
-/
theorem coefficientHomology_zero_iff_desc_mono :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔ Mono (coefficientCokernelDesc r S m) :=
  (coefficientHomology_zero_iff_nativeExact r S m).trans
    (S.map (coefficientFunctor r m)).exact_iff_mono_cokernel_desc

/-- **Actual zero coefficient homology is detected by injectivity
of the original descent function.**
For original `S,r,m`, the native module map `d_S` is injective precisely when
its earned coefficient homology object is zero.

Source: native module monomorphism/injectivity and the actual descent criterion.
-/
theorem coefficientHomology_zero_iff_desc_injective :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      Function.Injective (coefficientCokernelDesc r S m).hom :=
  (coefficientHomology_zero_iff_desc_mono r S m).trans (ModuleCat.mono_iff_injective _)

/-- **An actual cycle outside the original boundary range gives a nonzero native class.**
For original `S,r,m` and `z:Z_r^m(S)`, a proof `z∉B_r^m(S)` gives the nonzero
class of that same actual cycle, not an assumed homology outcome.

Source: the actual cycle-class boundary-zero equivalence.
-/
theorem coefficientCycleClass_nonzero_of_not_boundary
    (z : coefficientCycles r S m) (hz : z ∉ coefficientBoundaries r S m) :
    (coefficientCycleClass r S m).hom z ≠ 0 := by
  intro h
  exact hz ((coefficientCycleClass_zero_iff r S m z).mp h)

/-- **An actual killed vector without an original first-map lift
obstructs zero coefficient homology.**
For original `S,r,m`, `z:Q_r^m(S.X₂)` with `Q(S.g)(z)=0` and no actual first-map
preimage gives \(H(Q_r^m(S))\ne0\) as an object.

Source: the earned native lifting criterion on original module vectors.
-/
theorem coefficientHomology_nonzero_of_no_lift
    (z : coefficientObject r S.X₂ m) (hz : (coefficientMap r S.g m).hom z = 0)
    (hno : ¬ ∃ x : coefficientObject r S.X₁ m, (coefficientMap r S.f m).hom x = z) :
    ¬ IsZero ((coefficientHomologyFunctor r m).obj S) := by
  intro h
  exact hno ((coefficientHomology_zero_iff_lift r S m).mp h z hz)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
