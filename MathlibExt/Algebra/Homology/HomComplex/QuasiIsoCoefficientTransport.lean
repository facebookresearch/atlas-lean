/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.QuasiIsoInverseClass

/-!
# Cohomology transport with arbitrary coefficient complexes

An actual quasi-isomorphism between K-projective source complexes gives
an additive cohomology equivalence by precomposition with its constructed
inverse class. Combine it with native quasi-isomorphism postcomposition
to transport coefficients. Coefficient complexes require neither
K-projectivity nor flatness. Actual map squares and compositions give
the corresponding naturality and coherence laws.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe v u r

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K K' K'' L L' L'' M M' T : CochainComplex C ℤ}
  [K.IsKProjective] [K'.IsKProjective]

/-- A source quasi-isomorphism transports cohomology with every coefficient complex. -/
def sourceEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f] (n : ℤ) :
    CohomologyClass K L n ≃+ CohomologyClass K' L n where
  toFun x := (inverseClassOfQuasiIso f).comp x (zero_add n)
  invFun x := (mk (Cocycle.ofHom f)).comp x (zero_add n)
  left_inv x := by
    rw [← comp_assoc _ _ _ rfl (zero_add n) (by omega), hom_comp_inverseClass]
    exact precomp_id x
  right_inv x := by
    rw [← comp_assoc _ _ _ rfl (zero_add n) (by omega), inverseClass_comp_hom]
    exact precomp_id x
  map_add' x y := comp_add _ x y _

@[simp]
theorem sourceEquivOfQuasiIso_apply (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso f n x = (inverseClassOfQuasiIso f).comp x (zero_add n) := rfl

@[simp]
theorem sourceEquivOfQuasiIso_symm_apply (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K' L n) : (sourceEquivOfQuasiIso f n).symm x = x.precomp f := rfl

@[simp]
theorem sourceEquivOfQuasiIso_id (n : ℤ) (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso (𝟙 K) n x = x := by
  rw [sourceEquivOfQuasiIso_apply, inverseClass_id]
  exact precomp_id x

/-- Source transport commutes with every actual coefficient map. -/
theorem sourceEquivOfQuasiIso_postcomp (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K L n) (g : L ⟶ M) :
    sourceEquivOfQuasiIso f n (x.postcomp g) =
      (sourceEquivOfQuasiIso f n x).postcomp g :=
  (comp_assoc _ x (mk (Cocycle.ofHom g)) (zero_add n) (add_zero n) (by omega)).symm

/-- Source transport can be made before a native homogeneous product. -/
theorem sourceEquivOfQuasiIso_comp (f : K ⟶ K') [QuasiIso f] {a b c : ℤ}
    (x : CohomologyClass K L a) (y : CohomologyClass L M b) (h : a + b = c) :
    sourceEquivOfQuasiIso f c (x.comp y h) = (sourceEquivOfQuasiIso f a x).comp y h :=
  (comp_assoc _ x y (zero_add a) h (by omega)).symm

/-- Actual source squares give naturality without an assumed inverse-square law. -/
theorem sourceEquivOfQuasiIso_precomp_square [L.IsKProjective] [L'.IsKProjective]
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g]
    (a : K ⟶ L) (a' : K' ⟶ L') (h : f ≫ a' = a ≫ g) (n : ℤ)
    (x : CohomologyClass L M n) :
    sourceEquivOfQuasiIso f n (x.precomp a) =
      (sourceEquivOfQuasiIso g n x).precomp a' := by
  change (inverseClassOfQuasiIso f).comp
      ((mk (Cocycle.ofHom a)).comp x (zero_add n)) (zero_add n) = _
  rw [← comp_assoc _ _ _ rfl (zero_add n) (by omega), inverseClass_square f g a a' h]
  exact comp_assoc _ _ x rfl (zero_add n) (by omega)

/-- Successive source quasi-isomorphisms agree with their actual composite. -/
theorem sourceEquivOfQuasiIso_comp_maps [K''.IsKProjective]
    (f : K ⟶ K') (g : K' ⟶ K'') [QuasiIso f] [QuasiIso g] (n : ℤ)
    (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso g n (sourceEquivOfQuasiIso f n x) =
      sourceEquivOfQuasiIso (f ≫ g) n x := by
  rw [sourceEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_apply,
    sourceEquivOfQuasiIso_apply, inverseClass_comp]
  exact (comp_assoc _ _ x rfl (zero_add n) (by omega)).symm

/-- Actual homotopies identify source transports. -/
theorem sourceEquivOfQuasiIso_homotopy {f g : K ⟶ K'} [QuasiIso f] [QuasiIso g]
    (h : Homotopy f g) (n : ℤ) (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso f n x = sourceEquivOfQuasiIso g n x := by
  rw [sourceEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_apply, inverseClass_homotopy h]

/-- The source negative-map formula retains the integer negative, in every degree. -/
theorem sourceEquivOfQuasiIso_neg (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso (-f) n x = -sourceEquivOfQuasiIso f n x := by
  rw [sourceEquivOfQuasiIso_apply, inverseClass_neg, sourceEquivOfQuasiIso_apply]
  exact congrArg (fun z : CohomologyClass K L n →+ CohomologyClass K' L n => z x)
    (map_neg (compAddMonoidHom (zero_add n)) (inverseClassOfQuasiIso f))

/-- Transport by an actual source and coefficient quasi-isomorphism. -/
def coefficientEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f] (g : L ⟶ L') [QuasiIso g]
    (n : ℤ) : CohomologyClass K L n ≃+ CohomologyClass K' L' n :=
  (sourceEquivOfQuasiIso f n).trans (postcompEquivOfQuasiIso (K := K') g n)

@[simp]
theorem coefficientEquivOfQuasiIso_apply (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso f g n x = (sourceEquivOfQuasiIso f n x).postcomp g := rfl

@[simp]
theorem coefficientEquivOfQuasiIso_symm_apply (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) (x : CohomologyClass K' L' n) :
    (coefficientEquivOfQuasiIso f g n).symm x =
      ((postcompEquivOfQuasiIso (K := K') g n).symm x).precomp f := rfl

@[simp]
theorem coefficientEquivOfQuasiIso_target_id (f : K ⟶ K') [QuasiIso f] (n : ℤ)
    (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso f (𝟙 L) n x = sourceEquivOfQuasiIso f n x := postcomp_id _

@[simp]
theorem coefficientEquivOfQuasiIso_id (n : ℤ) (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso (𝟙 K) (𝟙 L) n x = x := by
  rw [coefficientEquivOfQuasiIso_target_id, sourceEquivOfQuasiIso_id]

/-- Actual coefficient squares give naturality with no coefficient-projectivity premise. -/
theorem coefficientEquivOfQuasiIso_target_square
    (f : K ⟶ K') [QuasiIso f] (g : L ⟶ L') (g' : M ⟶ M') [QuasiIso g] [QuasiIso g']
    (a : L ⟶ M) (a' : L' ⟶ M') (h : a ≫ g' = g ≫ a') (n : ℤ)
    (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso f g' n (x.postcomp a) =
      (coefficientEquivOfQuasiIso f g n x).postcomp a' := by
  rw [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_postcomp,
    postcomp_postcomp, h, ← postcomp_postcomp]
  rfl

/-- Actual source squares remain natural after arbitrary coefficient transport. -/
theorem coefficientEquivOfQuasiIso_source_square [L.IsKProjective] [L'.IsKProjective]
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g]
    (a : K ⟶ L) (a' : K' ⟶ L') (h : f ≫ a' = a ≫ g)
    (t : M ⟶ M') [QuasiIso t] (n : ℤ) (x : CohomologyClass L M n) :
    coefficientEquivOfQuasiIso f t n (x.precomp a) =
      (coefficientEquivOfQuasiIso g t n x).precomp a' := by
  rw [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_precomp_square f g a a' h,
    postcomp_precomp]
  rfl

/-- Both actual quasi-isomorphism changes satisfy their composition law. -/
theorem coefficientEquivOfQuasiIso_comp_maps [K''.IsKProjective]
    (f : K ⟶ K') (f' : K' ⟶ K'') [QuasiIso f] [QuasiIso f']
    (g : L ⟶ L') (g' : L' ⟶ L'') [QuasiIso g] [QuasiIso g'] (n : ℤ)
    (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso f' g' n (coefficientEquivOfQuasiIso f g n x) =
      coefficientEquivOfQuasiIso (f ≫ f') (g ≫ g') n x := by
  simp only [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_postcomp,
    sourceEquivOfQuasiIso_comp_maps, postcomp_postcomp]

/-- Native composition commutes with both source changes and arbitrary coefficient changes. -/
theorem coefficientEquivOfQuasiIso_comp [L.IsKProjective] [L'.IsKProjective]
    (f : K ⟶ K') (g : L ⟶ L') [QuasiIso f] [QuasiIso g]
    (t : M ⟶ M') [QuasiIso t] {a b c : ℤ}
    (x : CohomologyClass K L a) (y : CohomologyClass L M b) (h : a + b = c) :
    coefficientEquivOfQuasiIso f t c (x.comp y h) =
      (coefficientEquivOfQuasiIso f g a x).comp
        (coefficientEquivOfQuasiIso g t b y) h := by
  simp only [coefficientEquivOfQuasiIso_apply]
  rw [← comp_postcomp, postcomp_comp]
  have hy : (sourceEquivOfQuasiIso g b y).precomp g = y :=
    (sourceEquivOfQuasiIso g b).symm_apply_apply y
  rw [hy, ← sourceEquivOfQuasiIso_comp]

/-- A negative source map keeps its actual coefficient-transport sign. -/
theorem coefficientEquivOfQuasiIso_neg_source (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso (-f) g n x = -coefficientEquivOfQuasiIso f g n x := by
  rw [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_neg,
    coefficientEquivOfQuasiIso_apply]
  exact map_neg (postcompAddMonoidHom g n) _

section Scalar

variable {R : Type r} [Ring R] [Linear R C]

theorem sourceEquivOfQuasiIso_smul (f : K ⟶ K') [QuasiIso f] (n : ℤ) (r : R)
    (x : CohomologyClass K L n) :
    sourceEquivOfQuasiIso f n (r • x) = r • sourceEquivOfQuasiIso f n x := comp_smul _ r x _

theorem coefficientEquivOfQuasiIso_smul (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) (r : R) (x : CohomologyClass K L n) :
    coefficientEquivOfQuasiIso f g n (r • x) = r • coefficientEquivOfQuasiIso f g n x := by
  rw [coefficientEquivOfQuasiIso_apply, sourceEquivOfQuasiIso_smul,
    coefficientEquivOfQuasiIso_apply, postcomp, smul_comp]
  rfl

/-- The same coefficient transport is linear over every original scalar ring. -/
def coefficientLinearEquivOfQuasiIso (f : K ⟶ K') [QuasiIso f]
    (g : L ⟶ L') [QuasiIso g] (n : ℤ) :
    CohomologyClass K L n ≃ₗ[R] CohomologyClass K' L' n :=
  { coefficientEquivOfQuasiIso f g n with map_smul' := coefficientEquivOfQuasiIso_smul f g n }

end Scalar
end CochainComplex.HomComplex.CohomologyClass
