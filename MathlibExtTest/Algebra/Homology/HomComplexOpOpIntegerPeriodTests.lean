/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.HomComplexHomotopyFunctor
import MathlibExt.Algebra.Homology.HomotopyIsoTransport
import MathlibExt.Algebra.Homology.HomComplexFullFunctor
import MathlibExt.Algebra.Homology.HomComplexLinearFunctorHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.Tactic

/-!
# Double-opposite transport of an unbounded integer Hom complex

Every term of the original complex is `ℤ`; successive differentials are
alternately multiplication by three and zero. Its native End Hom complex
has a closed degree-one cochain that is not a boundary. The double-opposite
equivalence transports the actual differential, inverse and nonzero homology.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex
open CochainComplex.HomComplex

namespace HomComplexOpOpIntegerPeriodTests

private abbrev M := ModuleCat.{0} ℤ
private abbrev Z : M := ModuleCat.of ℤ ℤ

private def times (a : ℤ) : Z ⟶ Z := ModuleCat.ofHom (a • LinearMap.id)

private abbrev successorDifferential (n : ℤ) : Z ⟶ Z :=
  if n % 2 = 0 then times 3 else 0

private lemma successorDifferential_sq (n : ℤ) :
    successorDifferential n ≫ successorDifferential (n + 1) = 0 := by
  by_cases hn : n % 2 = 0
  · have hn' : (n + 1) % 2 ≠ 0 := by omega
    simp only [successorDifferential, if_pos hn, if_neg hn', comp_zero]
  · simp only [successorDifferential, if_neg hn, zero_comp]

private abbrev T : CochainComplex M ℤ :=
  CochainComplex.of (fun _ : ℤ => Z) successorDifferential successorDifferential_sq

private lemma T_d_successor (n : ℤ) : T.d n (n + 1) = successorDifferential n :=
  CochainComplex.of_d (fun _ : ℤ => Z) successorDifferential n

private abbrev Φ : M ⥤ Mᵒᵖᵒᵖ := CategoryTheory.opOp M

private instance : Φ.Additive where
  map_add := by intros; rfl

private abbrev Ψ : Mᵒᵖᵒᵖ ⥤ M := CategoryTheory.unopUnop M

private instance : Ψ.Additive where
  map_add := by intros; rfl

private lemma Φ_comp_Ψ : Φ ⋙ Ψ = 𝟭 M := rfl

private abbrev E := linearHomComplex ℤ T T
private abbrev ET := linearHomComplex ℤ
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)

private def step : Cochain T T 1 :=
  Cochain.single (K := T) (L := T) (p := 0) (q := 1) (times 1) 1

private def diagonal : Cochain T T 0 :=
  Cochain.single (K := T) (L := T) (p := 0) (q := 0) (times 2) 0 +
    Cochain.single (K := T) (L := T) (p := 1) (q := 1) (times 1) 0

private lemma step_origin : step.v 0 1 rfl (1 : ℤ) = 1 := by
  simp only [step, Cochain.single_v]
  rfl

private lemma diagonal_origin :
    diagonal.v 0 0 rfl (1 : ℤ) = 2 ∧ diagonal.v 1 1 rfl (1 : ℤ) = 1 := by
  norm_num [diagonal, Cochain.single, Cochain.v, Cochain.mk, times,
    HomologicalComplex.XIsoOfEq]

private lemma δ_origin (f : Cochain T T 0) :
    (HomComplex.δ 0 1 f).v 0 1 rfl (1 : ℤ) =
      3 * (f.v 0 0 rfl (1 : ℤ) - f.v 1 1 rfl (1 : ℤ)) := by
  rw [HomComplex.δ_zero_cochain_v]
  change 3 * f.v 0 0 rfl (1 : ℤ) - f.v 1 1 rfl (3 : ℤ) = _
  have hlinear : f.v 1 1 rfl (3 : ℤ) = 3 * f.v 1 1 rfl (1 : ℤ) := by
    simpa only [smul_eq_mul, mul_one] using
      (f.v 1 1 rfl).hom.map_smul (3 : ℤ) (1 : ℤ)
  rw [hlinear]
  ring

private lemma step_closed : HomComplex.δ 1 2 step = 0 := by
  apply Cochain.ext
  intro p q hpq
  rw [HomComplex.δ_v 1 2 rfl step p q hpq (q - 1) (p + 1) rfl rfl]
  by_cases hp : p = 0
  · subst p
    have hq : q = 2 := by omega
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    norm_num [step, Cochain.single, Cochain.v, Cochain.mk, T,
      CochainComplex.of.d, successorDifferential, times, HomologicalComplex.XIsoOfEq]
  · by_cases hp' : p + 1 = 0
    · have hp0 : p = -1 := by omega
      have hq : q = 1 := by omega
      subst p q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      norm_num [step, Cochain.single, Cochain.v, Cochain.mk, T,
        CochainComplex.of.d, successorDifferential, times, HomologicalComplex.XIsoOfEq]
    · simp only [step,
        Cochain.single_v_eq_zero (K := T) (L := T) (p := 0) (q := 1)
          (times 1) 1 p (q - 1) (by omega) hp,
        Cochain.single_v_eq_zero (K := T) (L := T) (p := 0) (q := 1)
          (times 1) 1 (p + 1) q (by omega) hp',
        zero_comp, comp_zero, smul_zero, zero_add, Cochain.zero_v]

private lemma step_not_boundary : ¬ ∃ g : Cochain T T 0, HomComplex.δ 0 1 g = step := by
  rintro ⟨g, hg⟩
  have h := congrArg (fun f : Cochain T T 1 => f.v 0 1 rfl (1 : ℤ)) hg
  rw [δ_origin, step_origin] at h
  omega

private lemma diagonal_boundary_three_step :
    HomComplex.δ 0 1 diagonal = (3 : ℤ) • step := by
  apply Cochain.ext
  intro p q hpq
  obtain rfl : q = p + 1 := hpq.symm
  by_cases hp : p = 0
  · subst p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    norm_num [HomComplex.δ_zero_cochain_v, diagonal, step, Cochain.single,
      Cochain.v, Cochain.mk, T, CochainComplex.of.d, successorDifferential,
      times, HomologicalComplex.XIsoOfEq] <;> ring
  · by_cases hp' : p = -1
    · subst p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      norm_num [HomComplex.δ_zero_cochain_v, diagonal, step, Cochain.single,
        Cochain.v, Cochain.mk, T, CochainComplex.of.d, successorDifferential,
        times, HomologicalComplex.XIsoOfEq] <;> ring
    · by_cases hp'' : p = 1
      · subst p
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        norm_num [HomComplex.δ_zero_cochain_v, diagonal, step, Cochain.single,
          Cochain.v, Cochain.mk, T, CochainComplex.of.d, successorDifferential,
          times, HomologicalComplex.XIsoOfEq] <;> ring
      · have hq : p + 1 ≠ 0 := by omega
        have hq' : p + 1 ≠ 1 := by omega
        simp [HomComplex.δ_zero_cochain_v, diagonal, step, Cochain.single,
          Cochain.v, Cochain.mk, hp, hp'', hq, hq', eq_comm]

private lemma source_not_exact : ¬ E.ExactAt 1 := by
  intro h
  have hs := (HomologicalComplex.exactAt_iff' (K := E) (i := 0) (j := 1) (k := 2)
    (by simp) (by simp)).1 h
  have hex := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).1 hs
  obtain ⟨g, hg⟩ := hex step (by exact step_closed)
  exact step_not_boundary ⟨g, hg⟩

private lemma source_homology_nonzero : ¬ IsZero (E.homology 1) := by
  intro h
  exact source_not_exact
    ((HomologicalComplex.exactAt_iff_isZero_homology (K := E) (i := 1)).2 h)

private lemma mapped_step_not_boundary :
    ¬ ∃ g : Cochain ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) 0,
        HomComplex.δ 0 1 g = step.map Φ := by
  exact fun h => step_not_boundary ((Cochain.mapFunctor_boundary_iff Φ step 0).1 h)

private lemma inverse_diagonal :
    (linearHomComplexFunctorIso ℤ Φ (C := T) (A := T)).inv.f 0
      (diagonal.map Φ) = diagonal := by
  let e := linearHomComplexFunctorIso ℤ Φ (C := T) (A := T)
  have h := congrArg (fun f : E ⟶ E => f.f 0 diagonal) e.hom_inv_id
  simpa only [e, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    ModuleCat.comp_apply, ModuleCat.id_apply, linearHomComplexFunctorIso_hom,
    linearHomComplexMapFunctor_f_apply] using h

private lemma actual_homology_hom_nonzero :
    (linearHomComplexHomologyFunctorIso ℤ Φ (C := T) (A := T) 1).hom ≠ 0 := by
  intro h
  let e := linearHomComplexHomologyFunctorIso ℤ Φ (C := T) (A := T) 1
  change e.hom = 0 at h
  have hid : 𝟙 (E.homology 1) = 0 := by
    rw [← e.hom_inv_id, h, zero_comp]
  exact source_homology_nonzero ((IsZero.iff_id_eq_zero _).2 hid)

example : T.d 0 1 (1 : ℤ) = 3 ∧ T.d 1 2 (1 : ℤ) = 0 := by
  rw [T_d_successor 0, T_d_successor 1]
  norm_num [successorDifferential, times]

example : (HomComplex.δ 0 1 diagonal).v 0 1 rfl (1 : ℤ) = 3 := by
  rw [δ_origin, diagonal_origin.1, diagonal_origin.2]
  norm_num

example : HomComplex.δ 1 2 step = 0 := step_closed

example : ¬ ∃ g : Cochain T T 0, HomComplex.δ 0 1 g = step := step_not_boundary

example : ∃ g : Cochain T T 0, HomComplex.δ 0 1 g = (3 : ℤ) • step :=
  ⟨diagonal, diagonal_boundary_three_step⟩

example :
    ¬ ∃ g : Cochain ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) 0,
        HomComplex.δ 0 1 g = step.map Φ := mapped_step_not_boundary

example :
    ((ET.d 0 1 ((linearHomComplexMapFunctor ℤ Φ (C := T) (A := T)).f 0 diagonal)).v
      0 1 rfl).unop.unop (1 : ℤ) = 3 := by
  change (((HomComplex.δ 0 1 (diagonal.map Φ)).v 0 1 rfl).unop.unop) (1 : ℤ) = 3
  rw [HomComplex.δ_map, Cochain.map_v]
  change (HomComplex.δ 0 1 diagonal).v 0 1 rfl (1 : ℤ) = 3
  rw [δ_origin, diagonal_origin.1, diagonal_origin.2]
  norm_num

example :
    ((linearHomComplexFunctorIso ℤ Φ (C := T) (A := T)).inv.f 0
      (diagonal.map Φ)).v 0 0 rfl (1 : ℤ) = 2 := by
  rw [inverse_diagonal]
  exact diagonal_origin.1

example : ¬ IsZero (E.homology 1) := source_homology_nonzero

example : ¬ ET.ExactAt 1 := by
  intro h
  exact source_not_exact
    ((linearHomComplexMapFunctor_exactAt_iff ℤ Φ (C := T) (A := T) 1).2 h)

example :
    (linearHomComplexHomologyFunctorIso ℤ Φ (C := T) (A := T) 1).hom ≠ 0 :=
  actual_homology_hom_nonzero

example :
    (((Cocycle.homOf (Cocycle.mapFunctor Φ
      (Cocycle.ofHom ((2 : ℤ) • 𝟙 T)))).f (-17)).unop.unop) (1 : ℤ) = 2 := by
  rw [Cocycle.mapFunctor_ofHom, Cocycle.homOf_ofHom_eq_self]
  rfl

example :
    (linearHomComplexHomologyFunctorIso ℤ Φ (C := T) (A := T) 1).hom ≫
      (linearHomComplexHomologyFunctorIso ℤ Ψ
        (C := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T)
        (A := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj T) 1).hom =
          𝟙 (E.homology 1) := by
  rw [← Iso.trans_hom, ← linearHomComplexHomologyFunctorIso_comp,
    Φ_comp_Ψ, linearHomComplexHomologyFunctorIso_hom,
    linearHomComplexMapFunctor_id, HomologicalComplex.homologyMap_id]

/-! Native nonzero null homotopy and full-functor preimage readers. -/

private def downward : Cochain T T (-1) :=
  Cochain.single (K := T) (L := T) (p := 1) (q := 0) (times 1) (-1)

private def downwardFamily (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel j i) :
    T.X i ⟶ T.X j :=
  downward.v i j (by change j + 1 = i at hij; omega)

private abbrev ground : T ⟶ T := Homotopy.nullHomotopicMap' downwardFamily

private lemma ground_cochain : HomComplex.δ (-1) 0 downward = Cochain.ofHom ground := by
  simpa only [ground, downwardFamily] using HomComplex.δ_neg_one_cochain downward

private def originalNullHomotopy : Homotopy ground 0 :=
  (Cochain.equivHomotopy ground 0).symm
    ⟨downward, by rw [ground_cochain, Cochain.ofHom_zero, add_zero]⟩

private lemma originalNullHomotopy_cochain :
    Cochain.ofHomotopy originalNullHomotopy = downward := by
  let x : {z : Cochain T T (-1) //
      Cochain.ofHom ground = HomComplex.δ (-1) 0 z + Cochain.ofHom (0 : T ⟶ T)} :=
    ⟨downward, by rw [ground_cochain, Cochain.ofHom_zero, add_zero]⟩
  change ((Cochain.equivHomotopy ground 0)
    ((Cochain.equivHomotopy ground 0).symm x)).1 = downward
  exact congrArg Subtype.val ((Cochain.equivHomotopy ground 0).apply_symm_apply x)

private lemma originalNullHomotopy_origin :
    originalNullHomotopy.hom 1 0 (1 : ℤ) = 1 := by
  change (Cochain.ofHomotopy originalNullHomotopy).v 1 0 rfl (1 : ℤ) = 1
  rw [originalNullHomotopy_cochain]
  simp only [downward, Cochain.single_v]
  rfl

private def sourceSignIso : T ≅ T where
  hom := -𝟙 T
  inv := -𝟙 T
  hom_inv_id := by simp
  inv_hom_id := by simp

example : ground.f 0 (1 : ℤ) = 3 := by
  change (Cochain.ofHom ground).v 0 0 rfl (1 : ℤ) = 3
  rw [← ground_cochain,
    HomComplex.δ_v (-1) 0 (by decide) downward 0 0 rfl (-1) 1 rfl rfl]
  norm_num [downward, Cochain.single, Cochain.v, Cochain.mk, T,
    CochainComplex.of.d, successorDifferential, times, HomologicalComplex.XIsoOfEq]

example : originalNullHomotopy.hom 1 0 (1 : ℤ) = 1 := originalNullHomotopy_origin

example : ((Φ.mapHomotopy originalNullHomotopy).hom 1 0).unop.unop (1 : ℤ) = 1 := by
  change originalNullHomotopy.hom 1 0 (1 : ℤ) = 1
  exact originalNullHomotopy_origin

example : Φ.preimageHomotopy (Φ.mapHomotopy originalNullHomotopy) =
    originalNullHomotopy :=
  Φ.preimageHomotopy_mapHomotopy originalNullHomotopy

example :
    ((linearHomComplexFunctorIso ℤ Φ (C := T) (A := T)).inv.f (-1)
      (Cochain.ofHomotopy (Φ.mapHomotopy originalNullHomotopy))).v 1 0 rfl (1 : ℤ) = 1 := by
  rw [linearHomComplexFunctorIso_inv_ofHomotopy,
    Φ.preimageHomotopy_mapHomotopy, originalNullHomotopy_cochain]
  simp only [downward, Cochain.single_v]
  rfl

example :
    HomComplex.δ (-1) 0
      ((linearHomComplexFunctorIso ℤ Φ (C := T) (A := T)).inv.f (-1)
        (Cochain.ofHomotopy (Φ.mapHomotopy originalNullHomotopy))) =
          Cochain.ofHom ground := by
  rw [linearHomComplexFunctorIso_inv_ofHomotopy_δ, Cochain.ofHom_zero, sub_zero]

example :
    Φ.preimageHomotopy (Ψ.preimageHomotopy
      ((Φ ⋙ Ψ).mapHomotopy originalNullHomotopy)) = originalNullHomotopy := by
  rw [← Φ.preimageHomotopy_compFunctor Ψ, (Φ ⋙ Ψ).preimageHomotopy_mapHomotopy]

example :
    (Homotopy.equivOfIso sourceSignIso (Iso.refl T) ground 0 originalNullHomotopy).hom
      1 0 (1 : ℤ) = -1 := by
  rw [Homotopy.equivOfIso_hom]
  change originalNullHomotopy.hom 1 0 (-1 : ℤ) = -1
  rw [(originalNullHomotopy.hom 1 0).hom.map_neg, originalNullHomotopy_origin]

example :
    (Homotopy.equivOfIso sourceSignIso (Iso.refl T) ground 0).symm
      (Homotopy.equivOfIso sourceSignIso (Iso.refl T) ground 0 originalNullHomotopy) =
        originalNullHomotopy :=
  (Homotopy.equivOfIso sourceSignIso (Iso.refl T) ground 0).symm_apply_apply _

end HomComplexOpOpIntegerPeriodTests
