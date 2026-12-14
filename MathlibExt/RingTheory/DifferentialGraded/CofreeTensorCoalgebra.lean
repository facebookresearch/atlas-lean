/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.RingTheory.DifferentialGraded.TensorCoalgebra
public import MathlibExt.RingTheory.DifferentialGraded.UniformConilpotence
import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration

/-!
# Finite-stage cofree maps into the tensor coalgebra

Let R be a commutative ring and C a cochain comonoid of R-modules indexed by ℤ.
A coaugmentation η and reduced coproduct b carry the stated `IsRedComul` data.
A uniform stage means that one finite iterate of b is zero as a morphism.
For a cochain map f from Coker(η) to V, the descended reduced-coproduct iterates
give the tensor-power components of a map from C to the tensor coalgebra of V.

The uniform zero iterate kills every component above a sufficient bound. The
map is therefore a finite sum of components followed by the original tensor
coalgebra inclusions. Enlarging the sufficient bound gives the same map.
The construction preserves counit and coproduct and bundles as a comonoid map.
The original length-one projection recovers f, and the map is natural in the
source coaugmentation data and the target cogenerator complex.

The degree-zero component uses the source counit and tensor-unit comparison.
Positive components use the actual coaugmentation quotient and tensor-power
maps. Recovery uses the native `Sigma.π` projection. The results require the
uniform morphism-level stage; no unrestricted cofree universal property is
asserted for merely elementwise conilpotent inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {C V : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [ComonObj C]

/-- Degree-zero component from the source counit through the degree-zero unit
iso. Public because the public `cofreeMap` assembly names it. -/
noncomputable def cofreeCompZero (V : CochainComplex (ModuleCat R) ℤ) :
    C ⟶ tensorPowObj V 0 :=
  ComonObj.counit (X := C) ≫ (tensorCoalgebraUnitIso V).inv

/-- Successor component: project to the coaugmentation coideal, follow the
descended `redComul` iterate, then map tensor powers along `f₀`.
Public because the public `cofreeMap` assembly names it. -/
noncomputable def cofreeCompSucc
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (n : ℕ) :
    C ⟶ tensorPowObj V (n + 1) :=
  coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) n ≫
    tensorPowMap f₀ (n + 1)

/-- Combined component family. Public because the public `cofreeMap`
assembly names it. -/
noncomputable def cofreeComp
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) : (n : ℕ) → (C ⟶ tensorPowObj V n)
  | 0 => cofreeCompZero (C := C) V
  | n + 1 => cofreeCompSucc η Δbar hRed f₀ n

theorem cofreeComp_zero
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) :
    cofreeComp η Δbar hRed f₀ 0 = cofreeCompZero (C := C) V :=
  rfl

theorem cofreeComp_succ
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (n : ℕ) :
    cofreeComp η Δbar hRed f₀ (n + 1) = cofreeCompSucc η Δbar hRed f₀ n :=
  rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] [ComonObj C] in
/-- Raw morphism-level iterates vanish above the uniform bound. Private. -/
private theorem redComulPowFrom_vanishAbove
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (N : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) (k : ℕ) :
    redComulPowFrom Δbar (N + 1 + k) = 0 := by
  induction k with
  | zero =>
    simpa using hN
  | succ k ih =>
    have hEq : N + 1 + (k + 1) = (N + 1 + k) + 1 := by omega
    rw [hEq, redComulPowFrom_succ, ih,
      CochainComplex.zero_tensorHom, CategoryTheory.Limits.comp_zero]
    rfl

/-- Raw and descended iterates commute with the coaugmentation projection.
Shared with the elementwise chain-map candidate. -/
theorem pi_redComulPowFrom_comm
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar) (n : ℕ) :
    redComulPowFrom Δbar n ≫ tensorPowMap (coaugCoidealπ η) (n + 1) =
      coaugCoidealπ η ≫
        redComulPowFrom (redComul η Δbar hRed) n := by
  induction n with
  | zero =>
    have hMap1 : tensorPowMap (coaugCoidealπ η) 1 =
        HomologicalComplex.tensorHom (𝟙 _) (coaugCoidealπ η) := rfl
    have h0 : redComulPowFrom Δbar 0 =
        (HomologicalComplex.leftUnitor C).symm.hom := rfl
    have h0' : redComulPowFrom (redComul η Δbar hRed) 0 =
        (HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom := rfl
    rw [h0, hMap1, h0']
    exact (CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality _).symm
  | succ n ih =>
    have hπ := redComul_π η Δbar hRed
    have hFac : HomologicalComplex.tensorHom
          (coaugCoidealπ η ≫
            redComulPowFrom (redComul η Δbar hRed) n)
          (coaugCoidealπ η) =
        HomologicalComplex.tensorHom (coaugCoidealπ η) (coaugCoidealπ η) ≫
          HomologicalComplex.tensorHom
            (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id]
    -- Combine the two tensor legs: this match stays inside well-typed subterms.
    have c1 : HomologicalComplex.tensorHom (redComulPowFrom Δbar n) (𝟙 C) ≫
          HomologicalComplex.tensorHom (tensorPowMap (coaugCoidealπ η) (n + 1))
            (coaugCoidealπ η) =
        HomologicalComplex.tensorHom
          (coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) n)
          (coaugCoidealπ η) := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.id_comp, ih]
    -- Cross the successor unfolding in term mode: `assoc` elaborates up to
    -- definitional unfolding, so no tactic matching crosses the node.
    have s1 : redComulPowFrom Δbar (n + 1) ≫
          tensorPowMap (coaugCoidealπ η) (n + 1 + 1) =
        Δbar ≫ (HomologicalComplex.tensorHom (redComulPowFrom Δbar n) (𝟙 C) ≫
          HomologicalComplex.tensorHom (tensorPowMap (coaugCoidealπ η) (n + 1))
            (coaugCoidealπ η)) :=
      Category.assoc _ _ _
    have s3 : Δbar ≫ (HomologicalComplex.tensorHom (redComulPowFrom Δbar n)
            (𝟙 C) ≫
          HomologicalComplex.tensorHom (tensorPowMap (coaugCoidealπ η) (n + 1))
            (coaugCoidealπ η)) =
        Δbar ≫ HomologicalComplex.tensorHom
          (coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) n)
          (coaugCoidealπ η) := by
      rw [c1]
    have s4 : Δbar ≫ HomologicalComplex.tensorHom
          (coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) n)
          (coaugCoidealπ η) =
        Δbar ≫ (HomologicalComplex.tensorHom (coaugCoidealπ η)
            (coaugCoidealπ η) ≫
          HomologicalComplex.tensorHom
            (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _)) := by
      rw [hFac]
    have mid : redComulPowFrom Δbar (n + 1) ≫
            tensorPowMap (coaugCoidealπ η) (n + 1 + 1) =
          Δbar ≫ (HomologicalComplex.tensorHom (coaugCoidealπ η)
              (coaugCoidealπ η) ≫
            HomologicalComplex.tensorHom
              (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _)) :=
      s1.trans (s3.trans s4)
    have fin : Δbar ≫ (HomologicalComplex.tensorHom (coaugCoidealπ η)
              (coaugCoidealπ η) ≫
            HomologicalComplex.tensorHom
              (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _)) =
          coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) (n + 1) := by
      rw [← Category.assoc, ← hπ, Category.assoc]
      rfl
    exact mid.trans fin

/-- Descended iterate vanishes at the uniform stage, via the projection and the
cokernel universal property. Private. -/
private theorem descVanish
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    (N : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) :
    redComulPowFrom (redComul η Δbar hRed) (N + 1) = 0 := by
  have hcomm := pi_redComulPowFrom_comm η Δbar hRed (N + 1)
  have h0 : coaugCoidealπ η ≫
      redComulPowFrom (redComul η Δbar hRed) (N + 1) = 0 := by
    rw [← hcomm, hN, CategoryTheory.Limits.zero_comp]
  have hkey : coaugCoidealπ η ≫
      redComulPowFrom (redComul η Δbar hRed) (N + 1) =
      coaugCoidealπ η ≫ (0 : _ ⟶ _) := by
    rw [h0, CategoryTheory.Limits.comp_zero]
  exact Cofork.IsColimit.hom_ext (cokernelIsCokernel η) hkey

/-- Descended iterates vanish above the uniform bound. Private. -/
private theorem descVanishAbove
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    (N : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) (k : ℕ) :
    redComulPowFrom (redComul η Δbar hRed) (N + 1 + k) = 0 := by
  induction k with
  | zero =>
    simpa using descVanish η Δbar hRed N hN
  | succ k ih =>
    have hEq : N + 1 + (k + 1) = (N + 1 + k) + 1 := by omega
    rw [hEq, redComulPowFrom_succ, ih,
      CochainComplex.zero_tensorHom, CategoryTheory.Limits.comp_zero]
    rfl

/-- Components vanish above the bound. Private. -/
private theorem cofreeCompVanish
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (N : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) (k : ℕ) :
    cofreeComp η Δbar hRed f₀ (N + 2 + k) = 0 := by
  have hEq : N + 2 + k = (N + 1 + k) + 1 := by omega
  rw [hEq, cofreeComp_succ]
  unfold cofreeCompSucc
  have hvan := descVanishAbove η Δbar hRed N hN k
  rw [hvan, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

/-- Explicit-bound finite-sum map into the tensor coalgebra carrier.
Public because the public `cofreeMap` names it; never a `Sigma.desc`. -/
noncomputable def cofreeMapN
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (N : ℕ) :
    C ⟶ tensorCoalgebraCarrier V :=
  Finset.sum (Finset.range (N + 2)) (fun i => cofreeComp η Δbar hRed f₀ i ≫
    tensorCoalgebraIncl V i)

/-- Enlarging the bound does not change the explicit map. Private. -/
private theorem cofreeMapN_independence
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (N M : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) (hNM : N ≤ M) :
    cofreeMapN η Δbar hRed f₀ N = cofreeMapN η Δbar hRed f₀ M := by
  unfold cofreeMapN
  apply Finset.sum_subset
    (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega)
  intro i _ hi
  simp only [Finset.mem_range] at hi ⊢
  push Not at hi
  have ⟨k, hk⟩ : ∃ k, i = N + 2 + k := ⟨i - (N + 2), by omega⟩
  rw [hk, cofreeCompVanish η Δbar hRed f₀ N hN k,
    CategoryTheory.Limits.zero_comp]

/-- The public map: finite sum at the uniform stage from `IsUniformlyConilpotent`.
-/
noncomputable def cofreeMap
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) :
    C ⟶ tensorCoalgebraCarrier V :=
  cofreeMapN η Δbar hRed f₀ (Classical.choose hU.exists_stage)

/-- The public map agrees with any sufficiently large explicit bound. Private. -/
private theorem cofreeMap_eq_cofreeMapN
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar)
    (N : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) :
    cofreeMap η Δbar hRed f₀ hU = cofreeMapN η Δbar hRed f₀ N := by
  unfold cofreeMap
  have hN' := Classical.choose_spec hU.exists_stage
  have hmax : cofreeMapN η Δbar hRed f₀ (Classical.choose hU.exists_stage) =
      cofreeMapN η Δbar hRed f₀ (max (Classical.choose hU.exists_stage) N) := by
    apply cofreeMapN_independence _ _ _ _ _ _ hN'
      (Nat.le_max_left _ _)
  have hmax2 : cofreeMapN η Δbar hRed f₀ N =
      cofreeMapN η Δbar hRed f₀ (max (Classical.choose hU.exists_stage) N) := by
    apply cofreeMapN_independence _ _ _ _ _ _ hN (Nat.le_max_right _ _)
  rw [hmax, ← hmax2]

/-- Explicit-bound counit compatibility. Private. -/
private theorem cofreeMapN_counit
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (N : ℕ) (_hN : redComulPowFrom Δbar (N + 1) = 0) :
    cofreeMapN η Δbar hRed f₀ N ≫ tensorCoalgebraCounit V =
      ComonObj.counit (X := C) := by
  unfold cofreeMapN
  rw [Preadditive.sum_comp]
  have h0mem : (0 : ℕ) ∈ Finset.range (N + 2) := by
    simp only [Finset.mem_range]
    omega
  have hvanish : ∀ i ∈ Finset.range (N + 2), i ≠ 0 →
      (cofreeComp η Δbar hRed f₀ i ≫ tensorCoalgebraIncl V i) ≫
        tensorCoalgebraCounit V = 0 := by
    intro i _ hi0
    rw [Category.assoc, tensorCoalgebraIncl_counit]
    cases i with
    | zero => exact absurd rfl hi0
    | succ n =>
      have hc : counitComponent V (n + 1) = 0 := rfl
      rw [hc, CategoryTheory.Limits.comp_zero]
  rw [Finset.sum_eq_single 0 hvanish (fun h => absurd h0mem h),
    cofreeComp_zero]
  unfold cofreeCompZero
  simp only [Category.assoc]
  have hι0 : tensorCoalgebraIncl V 0 ≫ tensorCoalgebraCounit V =
      (tensorCoalgebraUnitIso V).hom := by
    rw [tensorCoalgebraIncl_counit]
    rfl
  rw [hι0]
  have hIso : (tensorCoalgebraUnitIso V).inv ≫
      (tensorCoalgebraUnitIso V).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  rw [hIso, Category.comp_id]

/-- `cofreeMap` preserves the counit. -/
theorem cofreeMap_counit
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) :
    cofreeMap η Δbar hRed f₀ hU ≫ tensorCoalgebraCounit V =
      ComonObj.counit (X := C) := by
  obtain ⟨N, hN⟩ := hU.exists_stage
  rw [cofreeMap_eq_cofreeMapN η Δbar hRed f₀ hU N hN]
  exact cofreeMapN_counit η Δbar hRed f₀ N hN

/-- Successor components split through `Δbar`: the combined positive-degree
component followed by the finite-add coherence equals `Δbar` followed by the
tensor of the two components. Public because the elementwise uniqueness
proof reuses the C-side split; also used by `cofreeMapN_deconcat`.
From `redComulPowFrom_split_redComul` and `tensorPowObj_add_naturality`. -/
theorem cofreeComp_succ_split
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (m n : ℕ) :
    cofreeComp η Δbar hRed f₀ (m + 1 + (n + 1)) ≫
      (tensorPowObj_add V (m + 1) (n + 1)).hom =
    Δbar ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ (m + 1))
      (cofreeComp η Δbar hRed f₀ (n + 1)) := by
  simp only [cofreeComp_succ]
  unfold cofreeCompSucc
  change (coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) ((m + 1) + n) ≫
      tensorPowMap f₀ ((m + 1) + (n + 1))) ≫
      (tensorPowObj_add V (m + 1) (n + 1)).hom = _
  have hnat := tensorPowObj_add_naturality f₀ (m + 1) (n + 1)
  have hsplit := redComulPowFrom_split_redComul η Δbar hRed m n
  have hpi := redComul_π η Δbar hRed
  simp only [Category.assoc]
  rw [hnat]
  conv_lhs =>
    arg 2
    rw [← Category.assoc]
  rw [hsplit]
  conv_lhs =>
    arg 2
    rw [Category.assoc]
  conv_lhs =>
    arg 2
    arg 2
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
  rw [← Category.assoc (coaugCoidealπ η) _ _]
  rw [hpi]
  simp only [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom]

/-- The coaugmentation kills every positive-degree component. Private helper for
`cofreeMapN_deconcat` zero-leg cases: `η ≫ π = 0` via `coaugCoideal_condition`. -/
private theorem eta_cofreeComp_succ
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (n : ℕ) :
    η ≫ cofreeComp η Δbar hRed f₀ (n + 1) = 0 := by
  rw [cofreeComp_succ]
  unfold cofreeCompSucc
  simp only [← Category.assoc]
  simp only [coaugCoideal_condition, CategoryTheory.Limits.zero_comp]

/-- Comultiplication decomposition from `IsRedComul`. Private restatement of
`hRed.2.1` for `cofreeMapN_deconcat` case analysis on `Δbar` vs `η`-legs. -/
private theorem comul_decomp
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar) :
    ComonObj.comul (X := C) =
      Δbar +
        ((HomologicalComplex.leftUnitor C).inv ≫
          HomologicalComplex.tensorHom η (𝟙 C)) +
        ((HomologicalComplex.rightUnitor C).inv ≫
          HomologicalComplex.tensorHom (𝟙 C) η) -
        (ComonObj.counit (X := C) ≫
          (HomologicalComplex.leftUnitor _).inv ≫
          HomologicalComplex.tensorHom η η) :=
  hRed.2.1

/-- `Δbar` dies against a degree-zero left leg. Private helper for
`cofreeMapN_deconcat`: `cofreeCompZero` factors through the source counit,
which kills `Δbar` by `hRed.2.2.2.1`. -/
private theorem dbar_zeroLeft_succ
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (n : ℕ) :
    Δbar ≫ HomologicalComplex.tensorHom (cofreeCompZero (C := C) V)
      (cofreeComp η Δbar hRed f₀ (n + 1)) = 0 := by
  have hkill : Δbar ≫ HomologicalComplex.tensorHom (ComonObj.counit (X := C))
      (𝟙 C) = 0 := hRed.2.2.2.1
  have hG : cofreeComp η Δbar hRed f₀ (n + 1) =
      𝟙 C ≫ cofreeComp η Δbar hRed f₀ (n + 1) := (Category.id_comp _).symm
  have hfac : HomologicalComplex.tensorHom (cofreeCompZero (C := C) V)
        (cofreeComp η Δbar hRed f₀ (n + 1)) =
      HomologicalComplex.tensorHom (ComonObj.counit (X := C)) (𝟙 C) ≫
        HomologicalComplex.tensorHom ((tensorCoalgebraUnitIso V).inv)
          (cofreeComp η Δbar hRed f₀ (n + 1)) := by
    unfold cofreeCompZero
    conv_lhs => rw [hG]
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
  rw [hfac, ← Category.assoc, hkill, CategoryTheory.Limits.zero_comp]

/-- `Δbar` dies against a degree-zero right leg. Private helper for
`cofreeMapN_deconcat`, symmetric via `hRed.2.2.2.2`. -/
private theorem dbar_zeroRight_succ
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (n : ℕ) :
    Δbar ≫ HomologicalComplex.tensorHom (cofreeComp η Δbar hRed f₀ (n + 1))
      (cofreeCompZero (C := C) V) = 0 := by
  have hkill : Δbar ≫ HomologicalComplex.tensorHom (𝟙 C)
      (ComonObj.counit (X := C)) = 0 := hRed.2.2.2.2
  have hF : cofreeComp η Δbar hRed f₀ (n + 1) =
      𝟙 C ≫ cofreeComp η Δbar hRed f₀ (n + 1) := (Category.id_comp _).symm
  have hfac : HomologicalComplex.tensorHom (cofreeComp η Δbar hRed f₀ (n + 1))
        (cofreeCompZero (C := C) V) =
      HomologicalComplex.tensorHom (𝟙 C) (ComonObj.counit (X := C)) ≫
        HomologicalComplex.tensorHom (cofreeComp η Δbar hRed f₀ (n + 1))
          ((tensorCoalgebraUnitIso V).inv) := by
    unfold cofreeCompZero
    conv_lhs => rw [hF]
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
  rw [hfac, ← Category.assoc, hkill, CategoryTheory.Limits.zero_comp]

/-- Bidegree `(m+1,n+1)` law: full comultiplication against two positive
components equals the combined component followed by `tensorPowObj_add`.
Only the `Δbar` part of `comul_decomp` survives; both `η`-legs and the
double-`η` term die via `eta_cofreeComp_succ`. Private. -/
private theorem comul_comp_succ_succ
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (m n : ℕ) :
    ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ (m + 1))
      (cofreeComp η Δbar hRed f₀ (n + 1)) =
    cofreeComp η Δbar hRed f₀ (m + 1 + (n + 1)) ≫
      (tensorPowObj_add V (m + 1) (n + 1)).hom := by
  have hsplit := cofreeComp_succ_split η Δbar hRed f₀ m n
  have hdecomp := comul_decomp η Δbar hRed
  have hEta1 : η ≫ cofreeComp η Δbar hRed f₀ (m + 1) = 0 :=
    eta_cofreeComp_succ η Δbar hRed f₀ m
  have hEta2 : η ≫ cofreeComp η Δbar hRed f₀ (n + 1) = 0 :=
    eta_cofreeComp_succ η Δbar hRed f₀ n
  have hA : ((HomologicalComplex.leftUnitor C).inv ≫
      HomologicalComplex.tensorHom η (𝟙 C)) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ (m + 1))
        (cofreeComp η Δbar hRed f₀ (n + 1)) = 0 := by
    rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hEta1]
    simp only [CochainComplex.zero_tensorHom,
      CategoryTheory.Limits.comp_zero]
  have hB : ((HomologicalComplex.rightUnitor C).inv ≫
      HomologicalComplex.tensorHom (𝟙 C) η) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ (m + 1))
        (cofreeComp η Δbar hRed f₀ (n + 1)) = 0 := by
    rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hEta2]
    simp only [CochainComplex.tensorHom_zero,
      CategoryTheory.Limits.comp_zero]
  have hD : (ComonObj.counit (X := C) ≫
      (HomologicalComplex.leftUnitor _).inv ≫
      HomologicalComplex.tensorHom η η) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ (m + 1))
        (cofreeComp η Δbar hRed f₀ (n + 1)) = 0 := by
    rw [Category.assoc, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, hEta1]
    simp only [CochainComplex.zero_tensorHom,
      CategoryTheory.Limits.comp_zero]
  rw [hdecomp, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.add_comp,
    hA, hB, hD]
  simp only [add_zero, sub_zero]
  exact hsplit.symm

/-- Bidegree `(0,0)` law via the two counit laws and unitor coherence.
Private. -/
private theorem comul_comp_zero_zero
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) :
    ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ 0)
      (cofreeComp η Δbar hRed f₀ 0) =
    cofreeComp η Δbar hRed f₀ 0 ≫
      (tensorPowObj_add V 0 0).hom := by
  simp only [cofreeComp_zero]
  unfold cofreeCompZero
  -- `show` (default transparency) retypes unit iso and `add` to their
  -- definitional identities; `rw` with an `rfl`-equality would poison later
  -- tactics running under `implicit` transparency.
  change ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (ComonObj.counit (X := C) ≫ 𝟙 _)
      (ComonObj.counit (X := C) ≫ 𝟙 _) =
    (ComonObj.counit (X := C) ≫ 𝟙 _) ≫
      (HomologicalComplex.rightUnitor _).symm.hom
  simp only [Category.comp_id]
  have hSplit : HomologicalComplex.tensorHom (ComonObj.counit (X := C))
      (ComonObj.counit (X := C)) =
    HomologicalComplex.tensorHom (ComonObj.counit (X := C)) (𝟙 C) ≫
      HomologicalComplex.tensorHom (𝟙 _) (ComonObj.counit (X := C)) := by
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.id_comp]
  have hL : ComonObj.comul (X := C) ≫
      HomologicalComplex.tensorHom (ComonObj.counit (X := C)) (𝟙 C) =
    (HomologicalComplex.leftUnitor C).inv :=
    ComonObj.counit_comul C
  have hCounit2 : ComonObj.comul (X := C) ≫
      HomologicalComplex.tensorHom (ComonObj.counit (X := C))
        (ComonObj.counit (X := C)) =
    (HomologicalComplex.leftUnitor C).inv ≫
      HomologicalComplex.tensorHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
        (ComonObj.counit (X := C)) := by
    rw [hSplit, ← Category.assoc, hL]
  rw [hCounit2]
  have hNat : ComonObj.counit (X := C) ≫
      (HomologicalComplex.leftUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv =
      (HomologicalComplex.leftUnitor C).inv ≫
        HomologicalComplex.tensorHom (𝟙 (𝟙_ (CochainComplex (ModuleCat R) ℤ)))
          (ComonObj.counit (X := C)) :=
    CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality _
  have hUnit : (HomologicalComplex.leftUnitor (𝟙_ (CochainComplex (ModuleCat R) ℤ))).inv =
    (HomologicalComplex.rightUnitor _).symm.hom := by
    have hEq : HomologicalComplex.leftUnitor
        (𝟙_ (CochainComplex (ModuleCat R) ℤ)) =
      HomologicalComplex.rightUnitor _ :=
      Iso.ext CategoryTheory.MonoidalCategory.unitors_equal
    rw [hEq]
    rfl
  rw [← hNat, hUnit]

section EtaZeroInstance

set_option linter.style.haveILetI false

/-- The coaugmentation hits the degree-zero component as the unit iso inverse.
Private helper for `cofreeMapN_deconcat` mixed cases: `η ≫ counit = 𝟙` via
`IsComonHom.hom_counit` against the tensor-unit comonoid. The tensor-unit
instance must stay local (never global), hence the scoped linter suppression. -/
private theorem eta_cofreeComp_zero
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) :
    η ≫ cofreeComp η Δbar hRed f₀ 0 =
      (tensorCoalgebraUnitIso V).inv := by
  letI := ComonObj.instTensorUnit (CochainComplex (ModuleCat R) ℤ)
  haveI : IsComonHom η := hRed.1
  have hCounit : η ≫ ComonObj.counit (X := C) = 𝟙 _ :=
    IsComonHom.hom_counit η
  simp only [cofreeComp_zero]
  unfold cofreeCompZero
  rw [← Category.assoc, hCounit, Category.id_comp]

end EtaZeroInstance

/-- Bidegree `(0,j+1)` law: only the left-`η` leg survives; the `Δbar`,
right-`η`, and double-`η` terms die via `dbar_zeroLeft_succ` and
`eta_cofreeComp_succ`. The surviving coherence is `tensorPowObj_add_zero_left`
with left-unitor naturality. Private. -/
private theorem comul_comp_zero_succ
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (j : ℕ) :
    ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ 0)
      (cofreeComp η Δbar hRed f₀ (j + 1)) =
    cofreeComp η Δbar hRed f₀ (j + 1) ≫
      eqToHom (congrArg (tensorPowObj V) (Nat.zero_add (j + 1)).symm) ≫
        (tensorPowObj_add V 0 (j + 1)).hom := by
  have hdecomp := comul_decomp η Δbar hRed
  have hDbar : Δbar ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ 0)
      (cofreeComp η Δbar hRed f₀ (j + 1)) = 0 :=
    dbar_zeroLeft_succ η Δbar hRed f₀ j
  have hEta : η ≫ cofreeComp η Δbar hRed f₀ (j + 1) = 0 :=
    eta_cofreeComp_succ η Δbar hRed f₀ j
  have hEta0 := eta_cofreeComp_zero η Δbar hRed f₀
  have hR : ((HomologicalComplex.rightUnitor C).inv ≫
      HomologicalComplex.tensorHom (𝟙 C) η) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ 0)
        (cofreeComp η Δbar hRed f₀ (j + 1)) = 0 := by
    rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hEta]
    simp only [CochainComplex.tensorHom_zero,
      CategoryTheory.Limits.comp_zero]
  have hD : (ComonObj.counit (X := C) ≫
      (HomologicalComplex.leftUnitor _).inv ≫
      HomologicalComplex.tensorHom η η) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ 0)
        (cofreeComp η Δbar hRed f₀ (j + 1)) = 0 := by
    rw [Category.assoc, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, hEta]
    simp only [CochainComplex.tensorHom_zero,
      CategoryTheory.Limits.comp_zero]
  have h_add := tensorPowObj_add_zero_left V (j + 1)
  have h1 : eqToHom (congrArg (tensorPowObj V) (Nat.zero_add (j + 1)).symm) ≫
      (tensorPowObj_add V 0 (j + 1)).hom ≫
      (HomologicalComplex.leftUnitor (tensorPowObj V (j + 1))).hom = 𝟙 _ := by
    rw [h_add]
    exact Iso.inv_hom_id (eqToIso (congrArg (tensorPowObj V) (Nat.zero_add (j + 1))))
  have hback : (HomologicalComplex.leftUnitor (tensorPowObj V (j + 1))).inv =
      eqToHom (congrArg (tensorPowObj V) (Nat.zero_add (j + 1)).symm) ≫
        (tensorPowObj_add V 0 (j + 1)).hom := by
    simpa using IsIso.inv_eq_of_inv_hom_id
      (f := (HomologicalComplex.leftUnitor (tensorPowObj V (j + 1))).hom)
      (g := eqToHom (congrArg (tensorPowObj V) (Nat.zero_add (j + 1)).symm) ≫
        (tensorPowObj_add V 0 (j + 1)).hom) h1
  have hE_back : eqToHom (congrArg (tensorPowObj V) (Nat.zero_add (j + 1)).symm) ≫
      (tensorPowObj_add V 0 (j + 1)).hom =
      (HomologicalComplex.leftUnitor (tensorPowObj V (j + 1))).inv :=
    hback.symm
  have hU : (tensorCoalgebraUnitIso V).inv = 𝟙 _ := rfl
  have hS : ((HomologicalComplex.leftUnitor C).inv ≫
      HomologicalComplex.tensorHom η (𝟙 C)) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ 0)
        (cofreeComp η Δbar hRed f₀ (j + 1)) =
      cofreeComp η Δbar hRed f₀ (j + 1) ≫
        eqToHom (congrArg (tensorPowObj V) (Nat.zero_add (j + 1)).symm) ≫
          (tensorPowObj_add V 0 (j + 1)).hom := by
    rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hEta0,
      Category.id_comp, hE_back, hU]
    exact (CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality _).symm
  rw [hdecomp, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.add_comp,
    hDbar, hR, hD]
  simp only [zero_add, add_zero, sub_zero]
  exact hS

/-- Bidegree `(i+1,0)` law: only the right-`η` leg survives; the `Δbar`,
left-`η`, and double-`η` terms die via `dbar_zeroRight_succ` and
`eta_cofreeComp_succ`. The surviving coherence is `tensorPowObj_add_zero_right`
with right-unitor naturality. Private. -/
private theorem comul_comp_succ_zero
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (i : ℕ) :
    ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ (i + 1))
      (cofreeComp η Δbar hRed f₀ 0) =
    cofreeComp η Δbar hRed f₀ (i + 1) ≫
      eqToHom (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)).symm) ≫
        (tensorPowObj_add V (i + 1) 0).hom := by
  have hdecomp := comul_decomp η Δbar hRed
  have hDbar : Δbar ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ (i + 1))
      (cofreeComp η Δbar hRed f₀ 0) = 0 :=
    dbar_zeroRight_succ η Δbar hRed f₀ i
  have hEta : η ≫ cofreeComp η Δbar hRed f₀ (i + 1) = 0 :=
    eta_cofreeComp_succ η Δbar hRed f₀ i
  have hEta0 := eta_cofreeComp_zero η Δbar hRed f₀
  have hL : ((HomologicalComplex.leftUnitor C).inv ≫
      HomologicalComplex.tensorHom η (𝟙 C)) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ (i + 1))
        (cofreeComp η Δbar hRed f₀ 0) = 0 := by
    rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom, hEta]
    simp only [CochainComplex.zero_tensorHom,
      CategoryTheory.Limits.comp_zero]
  have hD : (ComonObj.counit (X := C) ≫
      (HomologicalComplex.leftUnitor _).inv ≫
      HomologicalComplex.tensorHom η η) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ (i + 1))
        (cofreeComp η Δbar hRed f₀ 0) = 0 := by
    rw [Category.assoc, Category.assoc,
      HomologicalComplex.tensorHom_comp_tensorHom, hEta]
    simp only [CochainComplex.zero_tensorHom,
      CategoryTheory.Limits.comp_zero]
  have h_addR := tensorPowObj_add_zero_right V (i + 1)
  have hR : (tensorPowObj_add V (i + 1) 0).hom ≫
      (HomologicalComplex.rightUnitor (tensorPowObj V (i + 1))).hom =
      (eqToIso (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)))).hom := by
    rw [h_addR]
    simp
  have h1R : eqToHom (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)).symm) ≫
      (tensorPowObj_add V (i + 1) 0).hom ≫
      (HomologicalComplex.rightUnitor (tensorPowObj V (i + 1))).hom = 𝟙 _ := by
    rw [hR]
    exact Iso.inv_hom_id (eqToIso (congrArg (tensorPowObj V) (Nat.add_zero (i + 1))))
  have hbackR : (HomologicalComplex.rightUnitor (tensorPowObj V (i + 1))).inv =
      eqToHom (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)).symm) ≫
        (tensorPowObj_add V (i + 1) 0).hom := by
    simpa using IsIso.inv_eq_of_inv_hom_id
      (f := (HomologicalComplex.rightUnitor (tensorPowObj V (i + 1))).hom)
      (g := eqToHom (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)).symm) ≫
        (tensorPowObj_add V (i + 1) 0).hom) h1R
  have hE_backR : eqToHom (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)).symm) ≫
      (tensorPowObj_add V (i + 1) 0).hom =
      (HomologicalComplex.rightUnitor (tensorPowObj V (i + 1))).inv :=
    hbackR.symm
  have hU : (tensorCoalgebraUnitIso V).inv = 𝟙 _ := rfl
  have hS : ((HomologicalComplex.rightUnitor C).inv ≫
      HomologicalComplex.tensorHom (𝟙 C) η) ≫
      HomologicalComplex.tensorHom
        (cofreeComp η Δbar hRed f₀ (i + 1))
        (cofreeComp η Δbar hRed f₀ 0) =
      cofreeComp η Δbar hRed f₀ (i + 1) ≫
        eqToHom (congrArg (tensorPowObj V) (Nat.add_zero (i + 1)).symm) ≫
          (tensorPowObj_add V (i + 1) 0).hom := by
    rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
      Category.id_comp, hEta0, hE_backR, hU]
    exact (CategoryTheory.MonoidalCategory.rightUnitor_inv_naturality _).symm
  rw [hdecomp, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.add_comp,
    hDbar, hL, hD]
  simp only [zero_add, add_zero, sub_zero]
  exact hS

/-- Bidegree `(0,0)` in split form: the comultiplication against two
degree-zero components followed by the tensor of inclusions equals the
degree-zero component followed by the `(0,0)` split. The split witness is an
explicit hypothesis (mirroring `incl_coassoc`, never a literal), so the
`rfl`-unfolding typechecks; the witness is substituted only afterwards, and
the closed transport is killed by `rfl`. Private. -/
private theorem comul_B_zero_zero_split
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (k : Fin (0 + 1)) (hk : k.val = 0) :
    (ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ 0)
      (cofreeComp η Δbar hRed f₀ 0)) ≫
      HomologicalComplex.tensorHom
        (tensorCoalgebraIncl V 0)
        (tensorCoalgebraIncl V 0) =
    cofreeComp η Δbar hRed f₀ 0 ≫
      splitMap V 0 k := by
  have hle : k.val ≤ 0 := by omega
  have hn1 : (0 : ℕ) = k.val + (0 - k.val) :=
    (Nat.add_sub_cancel' hle).symm
  have hsm : splitMap V 0 k =
      eqToHom (congrArg (tensorPowObj V) hn1) ≫
        (tensorPowObj_add V k.val (0 - k.val)).hom ≫
        HomologicalComplex.tensorHom
          (tensorCoalgebraIncl V k.val)
          (tensorCoalgebraIncl V (0 - k.val)) := rfl
  rw [hsm]
  have hkk : k = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hk
  subst hkk
  have hb := comul_comp_zero_zero η Δbar hRed f₀
  rw [hb]
  simp only [Category.assoc]
  have hE : eqToHom (congrArg (tensorPowObj V) hn1) = 𝟙 _ := rfl
  rw [hE, Category.id_comp]

/-- Bidegree `(0,b)` in split form, with the total degree as an explicit
equation hypothesis so callers can instantiate `t` with an unnormalized sum
and `rfl`. The split witness is explicit (as above); it is reverted before
the index rewrites so the `rw` motives stay well-typed, then reintroduced.
After normalizing `t` the split transport states a proposition definitionally
equal to the `comul_comp_zero_succ` transport (the `Nat.sub` against `0`
reduces), so `exact rfl` absorbs the difference. Private. -/
private theorem comul_B_zero_succ_split
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (t b : ℕ) (hb : 1 ≤ b) (h : 0 + b = t)
    (k : Fin (t + 1)) (hk : k.val = 0) :
    (ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ 0)
      (cofreeComp η Δbar hRed f₀ b)) ≫
      HomologicalComplex.tensorHom
        (tensorCoalgebraIncl V 0)
        (tensorCoalgebraIncl V b) =
    cofreeComp η Δbar hRed f₀ t ≫
      splitMap V t k := by
  cases b with
  | zero => exact absurd hb (by omega)
  | succ b' =>
    revert k
    subst h
    rw [Nat.zero_add]
    intro k hk
    have hk2 := k.2
    have hle : k.val ≤ b' + 1 := by omega
    have hn1 : b' + 1 = k.val + ((b' + 1) - k.val) :=
      (Nat.add_sub_cancel' hle).symm
    have hsm : splitMap V (b' + 1) k =
        eqToHom (congrArg (tensorPowObj V) hn1) ≫
          (tensorPowObj_add V k.val ((b' + 1) - k.val)).hom ≫
          HomologicalComplex.tensorHom
            (tensorCoalgebraIncl V k.val)
            (tensorCoalgebraIncl V ((b' + 1) - k.val)) := rfl
    rw [hsm]
    have hkk : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk
    subst hkk
    have hb2 := comul_comp_zero_succ η Δbar hRed f₀ b'
    rw [hb2]
    simp only [Category.assoc]
    exact rfl

omit [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj
      X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj
      X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  X₁.HasTensor₄ObjExt X₂ X₃
    X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  X₁.HasGoodTensor₁₂Tensor X₂
    X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)), X₁.HasGoodTensorTensor₂₃ X₂ X₃] in
/-- Loop-transport killer: `eqToHom` of a reflexive index transport is the
identity. Private `@[simp]` normalizer for split transports that close by
proof irrelevance (the two sides elaborate the same index equation). -/
@[simp] private theorem eqToHom_congrArg_self
    {V : CochainComplex (ModuleCat R) ℤ} (a : ℕ) (h : a = a) :
    eqToHom (congrArg (tensorPowObj V) h) = 𝟙 _ := by
  cases h
  rfl

/-- Bidegree `(a,0)` in split form, mirroring `comul_B_zero_succ_split`.
After normalizing `t` the surviving split carries the non-definitional
subtraction `(a'+1)-(a'+1)`; it is transported to `0` by an explicit `Eq.rec`
(as in `incl_counit_right`), so the closed transport matches
`comul_comp_succ_zero` up to proof irrelevance. Private. -/
private theorem comul_B_succ_zero_split
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (t a : ℕ) (ha : 1 ≤ a) (h : a + 0 = t)
    (k : Fin (t + 1)) (hk : k.val = a) :
    (ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ a)
      (cofreeComp η Δbar hRed f₀ 0)) ≫
      HomologicalComplex.tensorHom
        (tensorCoalgebraIncl V a)
        (tensorCoalgebraIncl V 0) =
    cofreeComp η Δbar hRed f₀ t ≫
      splitMap V t k := by
  cases a with
  | zero => exact absurd ha (by omega)
  | succ a' =>
    revert k
    subst h
    simp only [Nat.add_zero]
    intro k hk
    have hle : k.val ≤ a' + 1 := by omega
    have hn1 : a' + 1 = k.val + ((a' + 1) - k.val) :=
      (Nat.add_sub_cancel' hle).symm
    have hsm : splitMap V (a' + 1) k =
        eqToHom (congrArg (tensorPowObj V) hn1) ≫
          (tensorPowObj_add V k.val ((a' + 1) - k.val)).hom ≫
          HomologicalComplex.tensorHom
            (tensorCoalgebraIncl V k.val)
            (tensorCoalgebraIncl V ((a' + 1) - k.val)) := rfl
    -- Substitute the constructor form (closed bound proof, so no occurs-check
    -- failure); the `Eq.rec` motive below then matches up to definitional
    -- unfolding of the `.val` projections.
    have hkk : k = ⟨a' + 1, Nat.lt_succ_self _⟩ := Fin.ext hk
    subst hkk
    have hsub : (a' + 1) - (a' + 1) = 0 := by omega
    have hn1' : a' + 1 = (a' + 1) + 0 := by omega
    have hsm0 : splitMap V (a' + 1) ⟨a' + 1, Nat.lt_succ_self _⟩ =
        eqToHom (congrArg (tensorPowObj V) hn1') ≫
          (tensorPowObj_add V (a' + 1) 0).hom ≫
          HomologicalComplex.tensorHom
            (tensorCoalgebraIncl V (a' + 1))
            (tensorCoalgebraIncl V 0) :=
      Eq.rec (motive := fun x h => splitMap V (a' + 1) ⟨a' + 1, Nat.lt_succ_self _⟩ =
        eqToHom (congrArg (tensorPowObj V)
          (hn1.trans (congrArg (fun y => (a' + 1) + y) h))) ≫
          (tensorPowObj_add V (a' + 1) x).hom ≫
          HomologicalComplex.tensorHom
            (tensorCoalgebraIncl V (a' + 1))
            (tensorCoalgebraIncl V x))
        hsm hsub
    rw [hsm0]
    have hb2 := comul_comp_succ_zero η Δbar hRed f₀ a'
    rw [hb2]
    simp only [Category.assoc]

/-- Bidegree `(m+1,n+1)` in split form: the `Δbar` law `comul_comp_succ_succ`
has no transport, so the split transport (normalized from
`(m+1+(n+1))-(m+1)` to `n+1` by `Eq.rec`) is a reflexive loop killed by
`eqToHom_congrArg_self`. Public: the elementwise universal-property leaf
reuses this vanishing-free finite-bound cell. -/
theorem comul_B_succ_succ_split
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (t m n : ℕ)
    (h : m + 1 + (n + 1) = t)
    (k : Fin (t + 1)) (hk : k.val = m + 1) :
    (ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ (m + 1))
      (cofreeComp η Δbar hRed f₀ (n + 1))) ≫
      HomologicalComplex.tensorHom
        (tensorCoalgebraIncl V (m + 1))
        (tensorCoalgebraIncl V (n + 1)) =
    cofreeComp η Δbar hRed f₀ t ≫
      splitMap V t k := by
  revert k
  subst h
  intro k hk
  have hle : k.val ≤ m + 1 + (n + 1) := by omega
  have hn1 : m + 1 + (n + 1) = k.val + ((m + 1 + (n + 1)) - k.val) :=
    (Nat.add_sub_cancel' hle).symm
  have hsm : splitMap V (m + 1 + (n + 1)) k =
      eqToHom (congrArg (tensorPowObj V) hn1) ≫
        (tensorPowObj_add V k.val ((m + 1 + (n + 1)) - k.val)).hom ≫
        HomologicalComplex.tensorHom
          (tensorCoalgebraIncl V k.val)
          (tensorCoalgebraIncl V ((m + 1 + (n + 1)) - k.val)) := rfl
  -- Substitute the constructor form (closed bound proof, so no occurs-check
  -- failure); the `Eq.rec` motive below then matches up to definitional
  -- unfolding of the `.val` projections.
  have hkk : k = ⟨m + 1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ :=
    Fin.ext hk
  subst hkk
  have hsub : (m + 1 + (n + 1)) - (m + 1) = n + 1 := by omega
  have hsm1 : splitMap V (m + 1 + (n + 1)) ⟨m + 1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ =
      eqToHom (congrArg (tensorPowObj V)
        (hn1.trans (congrArg (fun y => (m + 1) + y) hsub))) ≫
        (tensorPowObj_add V (m + 1) (n + 1)).hom ≫
        HomologicalComplex.tensorHom
          (tensorCoalgebraIncl V (m + 1))
          (tensorCoalgebraIncl V (n + 1)) :=
    Eq.rec (motive := fun x h => splitMap V (m + 1 + (n + 1))
        ⟨m + 1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ =
      eqToHom (congrArg (tensorPowObj V)
        (hn1.trans (congrArg (fun y => (m + 1) + y) h))) ≫
        (tensorPowObj_add V (m + 1) x).hom ≫
        HomologicalComplex.tensorHom
          (tensorCoalgebraIncl V (m + 1))
          (tensorCoalgebraIncl V x))
      hsm hsub
  rw [hsm1]
  have hb := comul_comp_succ_succ η Δbar hRed f₀ m n
  rw [hb]
  simp only [Category.assoc, eqToHom_congrArg_self, Category.id_comp]

/-- Uniform bidegree law: comultiplication against components `i`, `j`
followed by the tensor of inclusions equals the combined component followed
by the `(i,j)` split. Dispatched to the four cases. Private. -/
private theorem bidegree_splitMap
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (i j : ℕ) :
    (ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ i)
      (cofreeComp η Δbar hRed f₀ j)) ≫
      HomologicalComplex.tensorHom
        (tensorCoalgebraIncl V i)
        (tensorCoalgebraIncl V j) =
    cofreeComp η Δbar hRed f₀ (i + j) ≫
      splitMap V (i + j) ⟨i, by omega⟩ := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      exact comul_B_zero_zero_split η Δbar hRed f₀ ⟨0, by omega⟩ rfl
    | succ j =>
      exact comul_B_zero_succ_split η Δbar hRed f₀ (0 + (j + 1)) (j + 1)
        (by omega) rfl ⟨0, by omega⟩ rfl
  | succ i =>
    cases j with
    | zero =>
      exact comul_B_succ_zero_split η Δbar hRed f₀ (i + 1 + 0) (i + 1)
        (by omega) rfl ⟨i + 1, by omega⟩ rfl
    | succ j =>
      exact comul_B_succ_succ_split η Δbar hRed f₀ (i + 1 + (j + 1)) i j
        rfl ⟨i + 1, by omega⟩ rfl

/-- Fused bidegree cell: comultiplication against one tensor of summed cells
equals the combined component followed by the split. Proved by fusion and one
local reassociation, then the uniform bidegree law. Kept as a standalone
rewrite rule so the big distribution `simp` in `cofreeMapN_deconcat` never runs
global `← Category.assoc` reassociation (which exhausts `whnf` heartbeats).
Public: the elementwise universal-property leaf reuses this vanishing-free
finite-bound cell. -/
theorem comul_tensorHom_fuse
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (i j : ℕ) :
    ComonObj.comul (X := C) ≫ HomologicalComplex.tensorHom
      (cofreeComp η Δbar hRed f₀ i ≫ tensorCoalgebraIncl V i)
      (cofreeComp η Δbar hRed f₀ j ≫ tensorCoalgebraIncl V j) =
    cofreeComp η Δbar hRed f₀ (i + j) ≫
      splitMap V (i + j) ⟨i, by omega⟩ := by
  rw [← HomologicalComplex.tensorHom_comp_tensorHom, ← Category.assoc,
    bidegree_splitMap η Δbar hRed f₀ i j]

/-- Explicit-bound deconcatenation compatibility. Private.
Proved from `redComulPowFrom_split_redComul`, `tensorPowObj_add_naturality`,
`tensorCoalgebraIncl_deconcat`, and finite-sum distributivity of `tensorHom`. -/
private theorem cofreeMapN_deconcat
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (N : ℕ) (hN : redComulPowFrom Δbar (N + 1) = 0) :
    cofreeMapN η Δbar hRed f₀ N ≫ tensorCoalgebraDeconcat V =
      ComonObj.comul (X := C) ≫
        HomologicalComplex.tensorHom (cofreeMapN η Δbar hRed f₀ N)
          (cofreeMapN η Δbar hRed f₀ N) := by
  unfold cofreeMapN
  rw [Preadditive.sum_comp]
  simp only [Category.assoc, tensorCoalgebraIncl_deconcat]
  unfold deconcatComponent
  simp only [Preadditive.comp_sum]
  -- Distribute the right-hand tensor product over both finite sums (ordered
  -- so the outer index stays `i`), fuse the tensor factors, and fire the
  -- uniform bidegree law at every `(i,j)`.
  simp only [HomologicalComplex.sum_tensorHom, Preadditive.comp_sum]
  simp only [HomologicalComplex.tensorHom_sum, Preadditive.comp_sum]
  simp only [comul_tensorHom_fuse η Δbar hRed f₀]
  -- Vanishing of bidegree terms above the uniform bound.
  have hBvan : ∀ i ∈ Finset.range (N + 2), ∀ j ∈ Finset.range (N + 2),
      N + 2 ≤ i + j →
      cofreeComp η Δbar hRed f₀ (i + j) ≫
        splitMap V (i + j) ⟨i, by omega⟩ = 0 := by
    intro i hi j hj hle
    have h0 : cofreeComp η Δbar hRed f₀ (i + j) = 0 := by
      obtain ⟨k, hk⟩ : ∃ k, i + j = N + 2 + k := ⟨i + j - (N + 2), by omega⟩
      rw [hk]
      exact cofreeCompVanish η Δbar hRed f₀ N hN k
    rw [h0, CategoryTheory.Limits.zero_comp]
  -- Left side as a sigma sum (exact definitional unfolding).
  have eL : (∑ t ∈ Finset.range (N + 2), ∑ k ∈ Finset.univ,
        cofreeComp η Δbar hRed f₀ t ≫ splitMap V t k)
      = ∑ tk ∈ (Finset.range (N + 2)).sigma
          (fun t => (Finset.univ : Finset (Fin (t + 1)))),
        cofreeComp η Δbar hRed f₀ tk.1 ≫ splitMap V tk.1 tk.2 :=
    (Finset.sum_sigma (Finset.range (N + 2))
      (fun t => (Finset.univ : Finset (Fin (t + 1))))
      (fun tk => cofreeComp η Δbar hRed f₀ tk.1 ≫ splitMap V tk.1 tk.2)).symm
  -- Reindex the sigma sum to the triangle product sum.
  have ebij : (∑ tk ∈ (Finset.range (N + 2)).sigma
          (fun t => (Finset.univ : Finset (Fin (t + 1)))),
        cofreeComp η Δbar hRed f₀ tk.1 ≫ splitMap V tk.1 tk.2)
      = ∑ p ∈ ((Finset.range (N + 2)) ×ˢ (Finset.range (N + 2))).filter
          (fun p => p.1 + p.2 < N + 2),
        cofreeComp η Δbar hRed f₀ (p.1 + p.2) ≫
          splitMap V (p.1 + p.2) ⟨p.1, by omega⟩ := by
    apply Finset.sum_nbij (fun tk => (tk.2.val, tk.1 - tk.2.val))
    · intro a ha
      obtain ⟨t, k⟩ := a
      have hmem := Finset.mem_sigma.mp ha
      obtain ⟨ht, -⟩ := hmem
      have htM : t < N + 2 := Finset.mem_range.mp ht
      change (k.val, t - k.val) ∈ ((Finset.range (N + 2)) ×ˢ
        (Finset.range (N + 2))).filter (fun p => p.1 + p.2 < N + 2)
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        constructor
        · apply Finset.mem_range.mpr
          omega
        · apply Finset.mem_range.mpr
          omega
      · change k.val + (t - k.val) < N + 2
        omega
    · intro a₁ ha₁ a₂ ha₂ heq
      obtain ⟨t₁, k₁⟩ := a₁
      obtain ⟨t₂, k₂⟩ := a₂
      simp only [] at heq
      have h1 : k₁.val = k₂.val := congrArg Prod.fst heq
      have h2 : t₁ - k₁.val = t₂ - k₂.val := congrArg Prod.snd heq
      have ht : t₁ = t₂ := by
        have e1 := Nat.add_sub_cancel' k₁.is_le
        have e2 := Nat.add_sub_cancel' k₂.is_le
        omega
      subst ht
      exact congrArg (Sigma.mk t₁) (Fin.ext h1)
    · intro b hb
      obtain ⟨i, j⟩ := b
      have hmem := Finset.mem_coe.mp hb
      have hmf := Finset.mem_filter.mp hmem
      obtain ⟨hprod, hcond⟩ := hmf
      have hcond' : i + j < N + 2 := hcond
      refine ⟨⟨i + j, ⟨i, by omega⟩⟩, ?_, ?_⟩
      · apply Finset.mem_coe.mpr
        apply Finset.mem_sigma.mpr
        constructor
        · exact Finset.mem_range.mpr hcond'
        · exact Finset.mem_univ _
      · change ((⟨i, by omega⟩ : Fin (i + j + 1)).val,
          (i + j) - (⟨i, by omega⟩ : Fin (i + j + 1)).val) = (i, j)
        refine Prod.ext rfl ?_
        change (i + j) - i = j
        omega
    · intro a ha
      obtain ⟨t, k⟩ := a
      have htk2 : k.val + (t - k.val) = t := Nat.add_sub_cancel' k.is_le
      have hsigma : (⟨k.val + (t - k.val), ⟨k.val, by omega⟩⟩ :
          Σ s, Fin (s + 1)) = ⟨t, k⟩ :=
        Sigma.ext htk2 ((Fin.heq_ext_iff (congrArg (· + 1) htk2)).mpr rfl)
      simp only []
      exact (congrArg (fun tk : Σ s, Fin (s + 1) =>
        cofreeComp η Δbar hRed f₀ tk.1 ≫ splitMap V tk.1 tk.2) hsigma).symm
  -- Triangle product sum back to the nested right-hand side.
  have eTRI : (∑ p ∈ ((Finset.range (N + 2)) ×ˢ (Finset.range (N + 2))).filter
        (fun p => p.1 + p.2 < N + 2),
      cofreeComp η Δbar hRed f₀ (p.1 + p.2) ≫
        splitMap V (p.1 + p.2) ⟨p.1, by omega⟩)
      = (∑ i ∈ Finset.range (N + 2), ∑ j ∈ Finset.range (N + 2),
        cofreeComp η Δbar hRed f₀ (i + j) ≫
          splitMap V (i + j) ⟨i, by omega⟩) := by
    have hsub2 : (∑ p ∈ ((Finset.range (N + 2)) ×ˢ
          (Finset.range (N + 2))).filter (fun p => p.1 + p.2 < N + 2),
        cofreeComp η Δbar hRed f₀ (p.1 + p.2) ≫
          splitMap V (p.1 + p.2) ⟨p.1, by omega⟩)
        = ∑ p ∈ (Finset.range (N + 2)) ×ˢ (Finset.range (N + 2)),
        cofreeComp η Δbar hRed f₀ (p.1 + p.2) ≫
          splitMap V (p.1 + p.2) ⟨p.1, by omega⟩ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnp
      obtain ⟨i, j⟩ := p
      have hprod := Finset.mem_product.mp hp
      have hi : i ∈ Finset.range (N + 2) := hprod.1
      have hj : j ∈ Finset.range (N + 2) := hprod.2
      have hnc : ¬ i + j < N + 2 := by
        intro hc
        exact hnp (Finset.mem_filter.mpr ⟨hp, hc⟩)
      have hle : N + 2 ≤ i + j := not_lt.mp hnc
      exact hBvan i hi j hj hle
    exact hsub2.trans (Finset.sum_product _ _ _)
  exact eL.trans (ebij.trans eTRI)

/-- `cofreeMap` preserves deconcatenation. -/
theorem cofreeMap_deconcat
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) :
    cofreeMap η Δbar hRed f₀ hU ≫ tensorCoalgebraDeconcat V =
      ComonObj.comul (X := C) ≫
        HomologicalComplex.tensorHom (cofreeMap η Δbar hRed f₀ hU)
          (cofreeMap η Δbar hRed f₀ hU) := by
  obtain ⟨N, hN⟩ := hU.exists_stage
  rw [cofreeMap_eq_cofreeMapN η Δbar hRed f₀ hU N hN]
  exact cofreeMapN_deconcat η Δbar hRed f₀ N hN

/-- `cofreeMap` is a comonoid morphism. -/
instance cofreeMap_isComonHom
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) :
    IsComonHom
      (cofreeMap η Δbar hRed f₀ hU) where
  hom_counit := cofreeMap_counit η Δbar hRed f₀ hU
  hom_comul := cofreeMap_deconcat η Δbar hRed f₀ hU

/-- The bundled `Comon` morphism. -/
noncomputable def cofreeMapComon
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) :
    Comon.Hom
      (Comon.mk C)
      (Comon.mk (tensorCoalgebraCarrier V)) where
  hom := cofreeMap η Δbar hRed f₀ hU

/-- Recovery of the cogenerator through the pinned `Sigma.π` length-one projection:
projecting the cofree map to tensor degree one recovers `f₀` after the
coaugmentation projection. -/
theorem cofreeMap_recover
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) :
    coaugCoidealπ η ≫ f₀ =
      cofreeMap η Δbar hRed f₀ hU ≫
        (Sigma.π (fun n => tensorPowObj V n) 1 ≫ eqToHom (by rfl) ≫
          (HomologicalComplex.leftUnitor V).hom) := by
  obtain ⟨N, hN⟩ := hU.exists_stage
  rw [cofreeMap_eq_cofreeMapN η Δbar hRed f₀ hU N hN]
  -- `change` (default transparency) retypes the goal to the `∐`-form, where the
  -- finite sum and `Sigma.π` both elaborate against the coproduct. Avoid `unfold`
  -- (dot-notation family breaks `rw` matching) and `show` (trips
  -- `linter.style.show` under `--wfail`).
  change coaugCoidealπ η ≫ f₀ =
      (Finset.sum (Finset.range (N + 2)) (fun i =>
        cofreeComp η Δbar hRed f₀ i ≫
          Sigma.ι (fun n => tensorPowObj V n) i)) ≫
        (Sigma.π (fun n => tensorPowObj V n) 1 ≫ eqToHom (by rfl) ≫
          (HomologicalComplex.leftUnitor V).hom)
  rw [Preadditive.sum_comp]
  simp only [Category.assoc]
  have hvanish : ∀ i ∈ Finset.range (N + 2), i ≠ 1 →
      cofreeComp η Δbar hRed f₀ i ≫
        (Sigma.ι (fun n => tensorPowObj V n) i ≫
          (Sigma.π (fun n => tensorPowObj V n) 1 ≫
            (eqToHom (by rfl) ≫ (HomologicalComplex.leftUnitor V).hom))) = 0 := by
    intro i _ hi
    conv_lhs =>
      arg 2
      rw [← Category.assoc, Sigma.ι_π_of_ne _ hi,
        CategoryTheory.Limits.zero_comp]
    exact CategoryTheory.Limits.comp_zero
  have hmem : (1 : ℕ) ∈ Finset.range (N + 2) := by
    simp only [Finset.mem_range]
    omega
  have hmem' : (1 : ℕ) ∉ Finset.range (N + 2) →
      cofreeComp η Δbar hRed f₀ 1 ≫
        (Sigma.ι (fun n => tensorPowObj V n) 1 ≫
          (Sigma.π (fun n => tensorPowObj V n) 1 ≫
            (eqToHom (by rfl) ≫ (HomologicalComplex.leftUnitor V).hom))) = 0 :=
    fun h => absurd hmem h
  rw [Finset.sum_eq_single 1 hvanish hmem']
  conv_rhs =>
    arg 2
    rw [← Category.assoc, Sigma.ι_π_eq_id, Category.id_comp]
  rw [cofreeComp_succ]
  unfold cofreeCompSucc
  have hR0 : redComulPowFrom (redComul η Δbar hRed) 0 =
      (HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom := rfl
  have hT1 : tensorPowMap f₀ 1 =
      HomologicalComplex.tensorHom (𝟙 _) f₀ := rfl
  rw [hR0, hT1]
  -- Clean the `𝟙` transport to the tensor unit. `rw` cannot abstract the
  -- `tensorPowObj _ 0` occurrence (motive failure: `tensorHom` instances
  -- depend on it); `simp` handles the dependency.
  simp only [tensorPowObj_zero]
  simp only [Category.assoc]
  have hnat' : HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
      (HomologicalComplex.leftUnitor V).hom =
      (HomologicalComplex.leftUnitor (coaugCoideal η)).hom ≫ f₀ :=
    CategoryTheory.MonoidalCategory.leftUnitor_naturality f₀
  have hself : (HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom ≫
      (HomologicalComplex.leftUnitor (coaugCoideal η)).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  -- Erase the `eqToHom` transport heterogeneously (`X ≫ eqToHom ≍ X`).
  have h1 : (HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
      (eqToHom (by rfl) ≫ (HomologicalComplex.leftUnitor V).hom)) ≍
      (HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
      (HomologicalComplex.leftUnitor V).hom) :=
    heq_comp rfl rfl rfl (HEq.rfl) (eqToHom_comp_heq _ _)
  have hfin : ((HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom ≫
      (HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
      (eqToHom (by rfl) ≫ (HomologicalComplex.leftUnitor V).hom))) = f₀ := by
    have h3 : ((HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom ≫
        (HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
        (eqToHom (by rfl) ≫ (HomologicalComplex.leftUnitor V).hom))) =
        ((HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom ≫
        (HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
        (HomologicalComplex.leftUnitor V).hom)) :=
      eq_of_heq (heq_comp rfl rfl rfl (HEq.rfl) h1)
    rw [h3, hnat', ← Category.assoc, hself, Category.id_comp]
  have hfin' : ((HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom ≫
      HomologicalComplex.tensorHom (𝟙 (HomologicalComplex.tensorUnit _ _)) f₀ ≫
      eqToHom (by rfl) ≫ (HomologicalComplex.leftUnitor V).hom) = f₀ :=
    (Category.assoc _ _ _).trans hfin
  exact congrArg (coaugCoidealπ η ≫ ·) hfin'.symm

/-- Reduced iterates commute with the coideal map, by induction. Shared
with the elementwise chain-map candidate. -/
theorem coideal_redPow_naturality
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {D : CochainComplex (ModuleCat R) ℤ}
    [ComonObj D]
    (ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D)
    (ΔbarD : D ⟶ HomologicalComplex.tensorObj D D)
    (hRedD : IsRedComul ηD ΔbarD)
    (u : D ⟶ C)
    (uC : coaugCoideal ηD ⟶ coaugCoideal η)
    (hπ : coaugCoidealπ ηD ≫ uC = u ≫ coaugCoidealπ η)
    (hΔ : u ≫ Δbar =
      ΔbarD ≫ HomologicalComplex.tensorHom u u)
    (n : ℕ) :
    uC ≫ redComulPowFrom (redComul η Δbar hRed) n =
      redComulPowFrom (redComul ηD ΔbarD hRedD) n ≫
        tensorPowMap uC (n + 1) := by
  induction n with
  | zero =>
    have hMap1 : tensorPowMap uC 1 =
        HomologicalComplex.tensorHom (𝟙 _) uC := rfl
    have h0 : redComulPowFrom (redComul η Δbar hRed) 0 =
        (HomologicalComplex.leftUnitor (coaugCoideal η)).symm.hom := rfl
    have h0' : redComulPowFrom (redComul ηD ΔbarD hRedD) 0 =
        (HomologicalComplex.leftUnitor (coaugCoideal ηD)).symm.hom := rfl
    rw [h0, hMap1, h0']
    exact CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality uC
  | succ n ih =>
    have hC := coideal_redComul_naturality η Δbar hRed ηD ΔbarD hRedD u uC hπ hΔ
    have hPowC : redComulPowFrom (redComul η Δbar hRed) (n + 1) =
        (redComul η Δbar hRed) ≫ HomologicalComplex.tensorHom
          (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _) := rfl
    have hPowD : redComulPowFrom (redComul ηD ΔbarD hRedD) (n + 1) =
        (redComul ηD ΔbarD hRedD) ≫ HomologicalComplex.tensorHom
          (redComulPowFrom (redComul ηD ΔbarD hRedD) n) (𝟙 _) := rfl
    have hMapS : tensorPowMap uC (n + 1 + 1) =
        HomologicalComplex.tensorHom (tensorPowMap uC (n + 1)) uC := rfl
    rw [hPowC, hPowD, hMapS]
    calc uC ≫ ((redComul η Δbar hRed) ≫ HomologicalComplex.tensorHom
            (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _)) =
          (uC ≫ redComul η Δbar hRed) ≫ HomologicalComplex.tensorHom
            (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _) := by
          rw [Category.assoc]
      _ = (redComul ηD ΔbarD hRedD ≫ HomologicalComplex.tensorHom uC uC) ≫
            HomologicalComplex.tensorHom
              (redComulPowFrom (redComul η Δbar hRed) n) (𝟙 _) := by
          rw [hC]
      _ = redComul ηD ΔbarD hRedD ≫ HomologicalComplex.tensorHom
            (uC ≫ redComulPowFrom (redComul η Δbar hRed) n) uC := by
          rw [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom]
          simp only [Category.comp_id]
      _ = redComul ηD ΔbarD hRedD ≫ HomologicalComplex.tensorHom
            (redComulPowFrom (redComul ηD ΔbarD hRedD) n ≫ tensorPowMap uC (n + 1))
            uC := by
          rw [ih]
      _ = redComul ηD ΔbarD hRedD ≫ HomologicalComplex.tensorHom
            (redComulPowFrom (redComul ηD ΔbarD hRedD) n) (𝟙 _) ≫
            HomologicalComplex.tensorHom (tensorPowMap uC (n + 1)) uC := by
          rw [HomologicalComplex.tensorHom_comp_tensorHom]
          simp only [Category.id_comp]

/-- Source components commute with precomposition. Shared with the
elementwise chain-map candidate. -/
theorem cofreeComp_source_naturality
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    {D : CochainComplex (ModuleCat R) ℤ}
    [ComonObj D]
    (ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D)
    (ΔbarD : D ⟶ HomologicalComplex.tensorObj D D)
    (hRedD : IsRedComul ηD ΔbarD)
    (f₀D : coaugCoideal ηD ⟶ V)
    (u : D ⟶ C)
    [IsComonHom u]
    (uC : coaugCoideal ηD ⟶ coaugCoideal η)
    (hπ : coaugCoidealπ ηD ≫ uC = u ≫ coaugCoidealπ η)
    (hΔ : u ≫ Δbar =
      ΔbarD ≫ HomologicalComplex.tensorHom u u)
    (hf : uC ≫ f₀ = f₀D)
    (i : ℕ) :
    u ≫ cofreeComp η Δbar hRed f₀ i =
      cofreeComp ηD ΔbarD hRedD f₀D i := by
  cases i with
  | zero =>
    rw [cofreeComp_zero, cofreeComp_zero]
    unfold cofreeCompZero
    have hcounit : u ≫ ComonObj.counit (X := C) = ComonObj.counit (X := D) :=
      IsComonHom.hom_counit u
    calc u ≫ (ComonObj.counit (X := C) ≫ (tensorCoalgebraUnitIso V).inv) =
          (u ≫ ComonObj.counit (X := C)) ≫ (tensorCoalgebraUnitIso V).inv := by
          rw [Category.assoc]
      _ = ComonObj.counit (X := D) ≫ (tensorCoalgebraUnitIso V).inv := by
          rw [hcounit]
  | succ n =>
    simp only [cofreeComp_succ]
    unfold cofreeCompSucc
    have hPow := coideal_redPow_naturality η Δbar hRed ηD ΔbarD hRedD u uC hπ hΔ n
    calc u ≫ (coaugCoidealπ η ≫ redComulPowFrom (redComul η Δbar hRed) n ≫
            tensorPowMap f₀ (n + 1)) =
          (u ≫ coaugCoidealπ η) ≫ redComulPowFrom (redComul η Δbar hRed) n ≫
            tensorPowMap f₀ (n + 1) := by
          simp only [Category.assoc]
      _ = (coaugCoidealπ ηD ≫ uC) ≫ redComulPowFrom (redComul η Δbar hRed) n ≫
            tensorPowMap f₀ (n + 1) := by
          rw [← hπ]
      _ = coaugCoidealπ ηD ≫ (uC ≫ redComulPowFrom (redComul η Δbar hRed) n) ≫
            tensorPowMap f₀ (n + 1) := by
          simp only [Category.assoc]
      _ = coaugCoidealπ ηD ≫ (redComulPowFrom (redComul ηD ΔbarD hRedD) n ≫
            tensorPowMap uC (n + 1)) ≫ tensorPowMap f₀ (n + 1) := by
          rw [hPow]
      _ = coaugCoidealπ ηD ≫ redComulPowFrom (redComul ηD ΔbarD hRedD) n ≫
            tensorPowMap f₀D (n + 1) := by
          rw [Category.assoc, ← tensorPowMap_comp, hf]

/-- Source naturality: precomposing with a comonoid map that respects the
coaugmentation and the reduced comultiplication. The coideal-level
compatibility is through the explicitly hypothesized induced map. -/
theorem cofreeMap_naturality_source
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V)
    (hU : IsUniformlyConilpotent η Δbar) {D : CochainComplex (ModuleCat R) ℤ}
    [ComonObj D]
    (ηD : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ D)
    (ΔbarD : D ⟶ HomologicalComplex.tensorObj D D)
    (hRedD : IsRedComul ηD ΔbarD)
    (hUD : IsUniformlyConilpotent ηD ΔbarD)
    (f₀D : coaugCoideal ηD ⟶ V)
    (u : D ⟶ C)
    [IsComonHom u]
    (uC : coaugCoideal ηD ⟶ coaugCoideal η)
    (hπ : coaugCoidealπ ηD ≫ uC = u ≫ coaugCoidealπ η)
    (hΔ : u ≫ Δbar =
      ΔbarD ≫ HomologicalComplex.tensorHom u u)
    (hf : uC ≫ f₀ = f₀D) :
    u ≫ cofreeMap η Δbar hRed f₀ hU =
      cofreeMap ηD ΔbarD hRedD f₀D hUD := by
  obtain ⟨N, hN⟩ := hU.exists_stage
  obtain ⟨M, hM⟩ := hUD.exists_stage
  let K := max N M
  have hNK : N ≤ K := Nat.le_max_left N M
  have hMK : M ≤ K := Nat.le_max_right N M
  have hNKeq : K + 1 = N + 1 + (K - N) := by omega
  have hMKeq : K + 1 = M + 1 + (K - M) := by omega
  have hK : redComulPowFrom Δbar (K + 1) = 0 := by
    rw [hNKeq]
    exact redComulPowFrom_vanishAbove Δbar N hN (K - N)
  have hKD : redComulPowFrom ΔbarD (K + 1) = 0 := by
    rw [hMKeq]
    exact redComulPowFrom_vanishAbove ΔbarD M hM (K - M)
  rw [cofreeMap_eq_cofreeMapN η Δbar hRed f₀ hU K hK,
    cofreeMap_eq_cofreeMapN ηD ΔbarD hRedD f₀D hUD K hKD]
  unfold cofreeMapN
  rw [Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Category.assoc,
    cofreeComp_source_naturality η Δbar hRed f₀ ηD ΔbarD hRedD f₀D u uC hπ hΔ hf i]

/-- Components commute with postcomposition of the cogenerator map.
Shared with the elementwise chain-map candidate. -/
theorem cofreeComp_naturality
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V W : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (g : V ⟶ W) (i : ℕ) :
    cofreeComp η Δbar hRed (f₀ ≫ g) i =
      cofreeComp η Δbar hRed f₀ i ≫ tensorPowMap g i := by
  cases i with
  | zero =>
    -- Bridge `tensorPowMap g 0` to `eqToHom`, which is well-typed at every
    -- transparency (`𝟙 _` would infer a mismatched type and poison matching).
    have eVW : tensorPowObj V 0 = tensorPowObj W 0 := rfl
    have mapg0_eq : tensorPowMap g 0 = eqToHom eVW := rfl
    rw [cofreeComp_zero, cofreeComp_zero]
    unfold cofreeCompZero
    rw [mapg0_eq, Category.assoc]
    congr 1
  | succ n =>
    simp only [cofreeComp_succ]
    unfold cofreeCompSucc
    rw [tensorPowMap_comp]
    simp only [Category.assoc]

/-- Target naturality: postcomposing the cogenerator map. -/
theorem cofreeMap_naturality_target
    (η : 𝟙_ (CochainComplex (ModuleCat R) ℤ) ⟶ C)
    (Δbar : C ⟶ HomologicalComplex.tensorObj C C)
    (hRed : IsRedComul η Δbar)
    {V W : CochainComplex (ModuleCat R) ℤ}
    (f₀ : coaugCoideal η ⟶ V) (g : V ⟶ W)
    (hU : IsUniformlyConilpotent η Δbar) :
    cofreeMap η Δbar hRed (f₀ ≫ g) hU =
      cofreeMap η Δbar hRed f₀ hU ≫ tensorCoalgebraMap g := by
  obtain ⟨N, hN⟩ := hU.exists_stage
  rw [cofreeMap_eq_cofreeMapN η Δbar hRed (f₀ ≫ g) hU N hN,
    cofreeMap_eq_cofreeMapN η Δbar hRed f₀ hU N hN]
  unfold cofreeMapN
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cofreeComp_naturality, Category.assoc, tensorCoalgebraIncl_map]

end CochainComplex
