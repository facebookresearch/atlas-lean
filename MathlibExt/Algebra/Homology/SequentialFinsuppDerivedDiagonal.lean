/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialFinsuppZeroSystemValues
public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppDiagonalNaturality

/-!
# The genuine unbounded derived coefficient-limit diagonal obstruction

The literal finite-prefix tower has original zero-padding sections.
Its all-integer zero-system complex therefore computes both native
composed units. The actual unbounded coefficient comparison has the
original finitely supported limit.post map under the independent unit
and homology charts.

The ordinary diagonal obstruction consequently gives a nonzero class in
the actual cohomology cokernel of this native comparison in every integer
degree. Thus exact finitely supported coefficients fail derived inverse-
limit commutation here. This is a coefficient-comparison obstruction,
without a claim that it is a nonzero R¹lim class or a CE obstruction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialFinsuppDerivedDiagonal

universe u

variable {R : Type u} [CommRing R]
  [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat.{u} R)]
  (M : ModuleCat.{u} R)

abbrev A := ModuleCat.SequentialPrefixModules.tower M
abbrev s := ModuleCat.SequentialPrefixModules.section_ M
abbrev hs := ModuleCat.SequentialPrefixModules.section_step M
abbrev I := SequentialFinsuppZeroSystemValues.complex (A M)
abbrev H (q : ℤ) := SequentialFinsuppZeroSystemValues.H (R := R) q
abbrev comparison := SequentialFinsuppZeroSystemValues.comparisonMap (A M)

/-- The target class comes from the actual diagonal and the independently
computed target unit value, not from inversion of the comparison map. -/
def targetClass (x : M) (q : ℤ) :=
  (SequentialFinsuppZeroSystemValues.rightValueIso (A M) (s M) (hs M) q).inv.hom
    (ModuleCat.SequentialFinsuppDiagonalLimit.diagonal M x)

def obstructionClass (x : M) (q : ℤ) : cokernel ((H (R := R) q).map (comparison M)) :=
  (cokernel.π ((H (R := R) q).map (comparison M))).hom (targetClass M x q)

/-- The actual cohomology cokernel projection retains the original
ordinary diagonal cokernel class through the earned native isomorphism. -/
theorem obstructionClass_value (x : M) (q : ℤ) :
    (SequentialFinsuppZeroSystemValues.cokernelIso (A M) (s M) (hs M) q).hom.hom
        (obstructionClass M x q) = ModuleCat.SequentialFinsuppLimitCokernel.diagonalClass M x := by
  change (cokernel.π ((H (R := R) q).map (comparison M)) ≫
    (SequentialFinsuppZeroSystemValues.cokernelIso (A M) (s M) (hs M) q).hom).hom
      (targetClass M x q) = _
  rw [SequentialFinsuppZeroSystemValues.cokernelIso_projection]
  change (cokernel.π (ModuleCat.SequentialFinsuppLimitComparison.comparison (A M))).hom
    ((SequentialFinsuppZeroSystemValues.rightValueIso (A M) (s M) (hs M) q).hom.hom
      (targetClass M x q)) = _
  rw [ModuleCat.hom_inv_apply]
  rfl

theorem obstructionClass_ne_zero (x : M) (hx : x ≠ 0) (q : ℤ) : obstructionClass M x q ≠ 0 := by
  intro h
  exact ModuleCat.SequentialFinsuppLimitCokernel.diagonalClass_ne_zero M x hx
    (by rw [← obstructionClass_value M x q, h, map_zero])

/-- This is the original target-value map followed by the actual native
cohomology cokernel projection, with no selected obstruction isomorphism as input. -/
def diagonalMap (q : ℤ) : M ⟶ cokernel ((H (R := R) q).map (comparison M)) :=
  ModuleCat.SequentialFinsuppDiagonalNaturality.diagonalMap M ≫
    (SequentialFinsuppZeroSystemValues.rightValueIso (A M) (s M) (hs M) q).inv ≫
    cokernel.π ((H (R := R) q).map (comparison M))

@[simp]
theorem diagonalMap_apply (x : M) (q : ℤ) : (diagonalMap M q).hom x = obstructionClass M x q := rfl

@[reassoc]
theorem diagonalMap_value (q : ℤ) :
    diagonalMap M q ≫ (SequentialFinsuppZeroSystemValues.cokernelIso (A M) (s M) (hs M) q).hom =
      ModuleCat.SequentialFinsuppDiagonalNaturality.cokernelMap M := by
  simp only [diagonalMap, Category.assoc]
  rw [SequentialFinsuppZeroSystemValues.cokernelIso_projection]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ModuleCat.SequentialFinsuppDiagonalNaturality.cokernelMap]

/-- The native cohomology obstruction contains an actual copy of the
original coefficient module in every integer degree. -/
instance diagonalMap_mono (q : ℤ) : Mono (diagonalMap M q) :=
  mono_of_mono_fac (diagonalMap_value M q)

/-- The actual fully localized derived comparison fails invertibility,
as detected by its original nonzero cohomology cokernel class. -/
theorem comparison_not_isIso (x : M) (hx : x ≠ 0) : ¬ IsIso (comparison M) := by
  intro h
  haveI := h
  have hπ : cokernel.π ((H (R := R) 0).map (comparison M)) = 0 := by
    apply (cancel_epi ((H (R := R) 0).map (comparison M))).1
    rw [cokernel.condition, comp_zero]
  exact obstructionClass_ne_zero M x hx 0 (by rw [obstructionClass, hπ]; rfl)

/-- The actual counterclass also detects failure of the global countable
product-preservation hypothesis for this exact coefficient functor. -/
theorem not_preservesCountableProducts (x : M) (hx : x ≠ 0) :
    ¬ (∀ (J : Type) [Countable J],
      PreservesLimitsOfShape (Discrete J) (ModuleCat.SequentialFinsuppCoefficient.functor R)) := by
  intro h
  letI : ∀ (J : Type) [Countable J],
      PreservesLimitsOfShape (Discrete J) (ModuleCat.SequentialFinsuppCoefficient.functor R) := h
  haveI := UnboundedExactLimitCoefficientDescent.comparison_isIso
    (ModuleCat.SequentialFinsuppCoefficient.functor R)
  exact comparison_not_isIso M x hx inferInstance

example : IsIso (AbelianInverseSystemDerivedLimit.unit (I M)) :=
  SequentialSplitRlimUnits.unit_isIso (I M)
    (SequentialFinsuppZeroSystemValues.sections (A M) (s M))
    (SequentialFinsuppZeroSystemValues.sections_id (A M) (s M) (hs M))

variable {M} {N : ModuleCat.{u} R}

def systemMap (f : M ⟶ N) : I M ⟶ I N :=
  ZeroDifferentialFamily.map
    (fun _ : ℤ => ModuleCat.SequentialFinsuppDiagonalNaturality.prefixMap f)

/-- The map is the native cokernel map of the actual two derived arrows,
using the original fully localized comparison naturality square. -/
def obstructionMap (f : M ⟶ N) (q : ℤ) :
    cokernel ((H (R := R) q).map (comparison M)) ⟶ cokernel ((H (R := R) q).map (comparison N)) :=
  cokernel.map _ _
    ((H (R := R) q).map ((UnboundedExactLimitCoefficientDescent.left
      (ModuleCat.SequentialFinsuppCoefficient.functor R)).map (DerivedCategory.Q.map (systemMap f))))
    ((H (R := R) q).map ((UnboundedExactLimitCoefficientDescent.right
      (ModuleCat.SequentialFinsuppCoefficient.functor R)).map (DerivedCategory.Q.map (systemMap f)))) (by
      have h := congrArg (fun g => (H (R := R) q).map g)
        ((UnboundedExactLimitCoefficientDescent.comparison
          (ModuleCat.SequentialFinsuppCoefficient.functor R)).naturality
            (DerivedCategory.Q.map (systemMap f)))
      simpa only [Functor.map_comp] using h.symm)

@[reassoc]
theorem obstructionMap_projection (f : M ⟶ N) (q : ℤ) :
    cokernel.π ((H (R := R) q).map (comparison M)) ≫ obstructionMap f q =
      (H (R := R) q).map ((UnboundedExactLimitCoefficientDescent.right
        (ModuleCat.SequentialFinsuppCoefficient.functor R)).map (DerivedCategory.Q.map (systemMap f))) ≫
          cokernel.π ((H (R := R) q).map (comparison N)) := by
  simp only [obstructionMap, cokernel.map, cokernel.π_desc]

@[reassoc]
theorem cokernelIso_naturality (f : M ⟶ N) (q : ℤ) :
    obstructionMap f q ≫ (SequentialFinsuppZeroSystemValues.cokernelIso (A N) (s N) (hs N) q).hom =
      (SequentialFinsuppZeroSystemValues.cokernelIso (A M) (s M) (hs M) q).hom ≫
        ModuleCat.SequentialFinsuppLimitCokernel.obstructionMap (A M)
          (ModuleCat.SequentialFinsuppDiagonalNaturality.prefixMap f) := by
  apply (cancel_epi (cokernel.π ((H (R := R) q).map (comparison M)))).1
  simp only [Category.assoc]
  rw [obstructionMap_projection_assoc, SequentialFinsuppZeroSystemValues.cokernelIso_projection,
    SequentialFinsuppZeroSystemValues.cokernelIso_projection_assoc,
    ModuleCat.SequentialFinsuppLimitCokernel.obstructionMap_projection]
  rw [SequentialFinsuppZeroSystemValues.rightValueIso_naturality_assoc]

/-- The actual module inclusion in each cohomology cokernel is natural
under the original coefficient-module and derived system maps. -/
@[reassoc]
theorem diagonalMap_naturality (f : M ⟶ N) (q : ℤ) :
    diagonalMap M q ≫ obstructionMap f q = f ≫ diagonalMap N q := by
  apply (cancel_mono (SequentialFinsuppZeroSystemValues.cokernelIso (A N) (s N) (hs N) q).hom).1
  simp only [Category.assoc]
  rw [cokernelIso_naturality, diagonalMap_value_assoc, diagonalMap_value,
    ModuleCat.SequentialFinsuppDiagonalNaturality.cokernel_naturality]

end CochainComplex.SequentialFinsuppDerivedDiagonal
