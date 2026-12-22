/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialPrimitiveCriterion

/-!
# Compatible primitives and the class in the actual native limit

The evaluated limiting cone compares canonically with the kernel of the
identity-minus-shift map. It assembles compatible primitives into the actual
limit complex, using preservation of kernels and limits, not preservation of
homology by inverse limits. The cycle-choice obstruction therefore detects
the vanishing of the original limit-cycle class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex.SequentialPrimitiveLimitClass

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) {U V : C}

local instance evaluatedHasLimit (i : ℤ) :
    HasLimit (T ⋙ HomologicalComplex.eval C (.up ℤ) i) :=
  hasLimit_of_sequential_product_and_kernel _

local instance complexHasLimit : HasLimit T := by infer_instance

def evaluatedKernelIso : (limit T).X n ≅
    kernel (sequentialDifference (T ⋙ HomologicalComplex.eval C (.up ℤ) n)) :=
  (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) n) (limit.isLimit T)).
    conePointUniqueUpToIso
      (sequentialKernelConeIsLimit (T ⋙ HomologicalComplex.eval C (.up ℤ) n))

def compatiblePrimitive (y : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n)
    (hc : ∀ m, y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m) :
    V ⟶ (limit T).X n := by
  let E := T ⋙ HomologicalComplex.eval C (.up ℤ) n
  let p : V ⟶ sequentialProduct E := Pi.lift y
  have hp : p ≫ sequentialDifference E = 0 := by
    apply Pi.hom_ext
    intro m
    simp only [p, Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
      Pi.lift_comp_π, E, Functor.comp_map, SequentialPrimitiveDefect.transition,
      hc, sub_self, zero_comp]
  exact kernel.lift (sequentialDifference E) p hp ≫ (evaluatedKernelIso T n).inv

@[reassoc]
theorem compatiblePrimitive_projection (y : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n)
    (hc : ∀ m, y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m)
    (m : ℕ) : compatiblePrimitive T n y hc ≫ (limit.π T (op m)).f n = y m := by
  have he := IsLimit.conePointUniqueUpToIso_inv_comp
    (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) n) (limit.isLimit T))
    (sequentialKernelConeIsLimit (T ⋙ HomologicalComplex.eval C (.up ℤ) n)) (op m)
  change (evaluatedKernelIso T n).inv ≫ (limit.π T (op m)).f n =
    kernel.ι (sequentialDifference (T ⋙ HomologicalComplex.eval C (.up ℤ) n)) ≫
      Pi.π (fun m => (T.obj (op m)).X n) m at he
  simp only [compatiblePrimitive, Category.assoc, he, kernel.lift_ι_assoc, Pi.lift_comp_π]

/-- The actual chosen limit cycle gives its canonical compatible finite-cycle input. -/
def input (z : U ⟶ (limit T).cycles (n + 1)) :
    (Functor.const ℕᵒᵖ).obj U ⟶ T ⋙ cyclesFunctor C (.up ℤ) (n + 1) where
  app m := z ≫ cyclesMap (limit.π T m) (n + 1)
  naturality {a b} f := by
    have h := (limit.cone T).π.naturality f
    change (𝟙 (limit T)) ≫ limit.π T b = limit.π T a ≫ T.map f at h
    rw [Category.id_comp] at h
    simpa only [Category.id_comp, Category.assoc, cyclesMap_comp] using
      congrArg (fun k => z ≫ cyclesMap k (n + 1)) h

theorem compatiblePrimitive_d (z : U ⟶ (limit T).cycles (n + 1)) (q : V ⟶ U)
    (y : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n)
    (hy : ∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
      q ≫ (input T n z).app (op m) ≫ (T.obj (op m)).iCycles (n + 1))
    (hc : ∀ m, y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m) :
    compatiblePrimitive T n y hc ≫ (limit T).d n (n + 1) =
      q ≫ z ≫ (limit T).iCycles (n + 1) := by
  apply (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) (n + 1))
    (limit.isLimit T)).hom_ext
  intro m
  rcases m with ⟨m⟩
  change (compatiblePrimitive T n y hc ≫ (limit T).d n (n + 1)) ≫
      (limit.π T (op m)).f (n + 1) =
    (q ≫ z ≫ (limit T).iCycles (n + 1)) ≫ (limit.π T (op m)).f (n + 1)
  rw [Category.assoc, ← (limit.π T (op m)).comm n (n + 1),
    ← Category.assoc, compatiblePrimitive_projection, hy]
  simp only [input, Category.assoc, HomologicalComplex.cyclesMap_i]

/-- The actual limit-cycle class vanishes exactly when compatible primitives exist locally. -/
theorem homologyπ_zero_iff_compatible (z : U ⟶ (limit T).cycles (n + 1)) :
    z ≫ (limit T).homologyπ (n + 1) = 0 ↔
      ∃ (V : C) (q : V ⟶ U) (y : ∀ m : ℕ, V ⟶ (T.obj (op m)).X n),
        Epi q ∧
          (∀ m, y m ≫ (T.obj (op m)).d n (n + 1) =
            q ≫ (input T n z).app (op m) ≫ (T.obj (op m)).iCycles (n + 1)) ∧
          (∀ m, y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m) := by
  constructor
  · intro hz
    let V := FiniteBoundaryCorrection.cover (limit T) n (n + 1) z hz
    let q := FiniteBoundaryCorrection.coverMap (limit T) n (n + 1) z hz
    let w := FiniteBoundaryCorrection.primitive (limit T) n (n + 1) z hz
    haveI : Epi q := FiniteBoundaryCorrection.coverMap_epi (limit T) n (n + 1)
      ((ComplexShape.up ℤ).prev_eq' (by rfl)) z hz
    let y (m : ℕ) := w ≫ (limit.π T (op m)).f n
    have hy (m : ℕ) : y m ≫ (T.obj (op m)).d n (n + 1) =
        q ≫ (input T n z).app (op m) ≫ (T.obj (op m)).iCycles (n + 1) := by
      simp only [y, Category.assoc, (limit.π T (op m)).comm n (n + 1)]
      rw [← Category.assoc, FiniteBoundaryCorrection.primitive_projection]
      simp only [input, Category.assoc, HomologicalComplex.cyclesMap_i]
    have hc (m : ℕ) : y (m + 1) ≫ (SequentialPrimitiveDefect.transition T m).f n = y m := by
      have h := (limit.cone T).π.naturality (homOfLE (Nat.le_succ m)).op
      change (𝟙 (limit T)) ≫ limit.π T (op m) =
        limit.π T (op (m + 1)) ≫ SequentialPrimitiveDefect.transition T m at h
      rw [Category.id_comp] at h
      simpa only [y, Category.assoc, HomologicalComplex.comp_f] using
        congrArg (fun k => w ≫ k.f n) h.symm
    exact ⟨V, q, y, inferInstance, hy, hc⟩
  · rintro ⟨V, q, y, hq, hy, hc⟩
    haveI : Epi q := hq
    have hcycle : q ≫ z = compatiblePrimitive T n y hc ≫ (limit T).toCycles n (n + 1) := by
      apply (cancel_mono ((limit T).iCycles (n + 1))).1
      simp only [Category.assoc, HomologicalComplex.toCycles_i]
      exact (compatiblePrimitive_d T n z q y hy hc).symm
    apply (cancel_epi q).1
    calc
      q ≫ (z ≫ (limit T).homologyπ (n + 1)) =
          (q ≫ z) ≫ (limit T).homologyπ (n + 1) := (Category.assoc _ _ _).symm
      _ = (compatiblePrimitive T n y hc ≫ (limit T).toCycles n (n + 1)) ≫
          (limit T).homologyπ (n + 1) := congrArg (fun t => t ≫ _) hcycle
      _ = 0 := by
        simp only [Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
      _ = q ≫ 0 := (comp_zero).symm

section Obstruction

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- The descended Roos obstruction detects this ORIGINAL limit-cycle class. -/
theorem canonicalObstruction_zero_iff_homologyπ_zero
    (z : U ⟶ (limit T).cycles (n + 1))
    (hX : ∀ m : ℕ, (input T n z).app (op m) ≫ (T.obj (op m)).homologyπ (n + 1) = 0) :
    SequentialPrimitiveCriterion.canonicalObstruction T n (input T n z) hX = 0 ↔
      z ≫ (limit T).homologyπ (n + 1) = 0 :=
  (SequentialPrimitiveCriterion.canonicalObstruction_zero_iff_compatible T n
    (input T n z) hX).trans (homologyπ_zero_iff_compatible T n z).symm

end Obstruction

end HomologicalComplex.SequentialPrimitiveLimitClass
