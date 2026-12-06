/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.CoefficientConnecting
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# An unbounded mixed Bockstein model

The positive degrees use two commuting square-zero coordinate operators N
and Q. The differential is 3N, and B has alternating signs on Q. Degree one
is the kernel coordinate pair; this keeps the actual connective boundary
identity. Reduction modulo three therefore has a genuine Bockstein whose
interaction with B distinguishes the minus sign.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u

namespace MixedComplex.BocksteinModel

variable (M : ModuleCat.{u} ℤ)

/-- The lower coordinate pair. -/
abbrev pair : ModuleCat.{u} ℤ := ModuleCat.of ℤ (M × M)

/-- The four-coordinate positive-degree term. -/
abbrev quad : ModuleCat.{u} ℤ := ModuleCat.of ℤ ((M × M) × (M × M))

/-- The nilpotent coordinate operator on a pair. -/
def τ : pair M ⟶ pair M := ModuleCat.ofHom
  { toFun p := (p.2, 0)
    map_add' := by intro p q; ext <;> simp
    map_smul' := by intro r p; ext <;> simp }

/-- The nilpotent vertical coordinate operator. -/
def N : quad M ⟶ quad M := ModuleCat.ofHom
  { toFun p := (p.2, 0)
    map_add' := by intro p q; ext <;> simp
    map_smul' := by intro r p; ext <;> simp }

/-- The independent nilpotent horizontal coordinate operator. -/
def Q : quad M ⟶ quad M := ModuleCat.ofHom
  { toFun p := ((p.1.2, 0), (p.2.2, 0))
    map_add' := by intro p q; ext <;> simp
    map_smul' := by intro r p; ext <;> simp }

abbrev inclusion : pair M ⟶ quad M := ModuleCat.ofHom (LinearMap.inl ℤ (M × M) (M × M))
abbrev projection : quad M ⟶ pair M := ModuleCat.ofHom (LinearMap.snd ℤ (M × M) (M × M))

@[reassoc (attr := simp)]
theorem τ_sq : τ M ≫ τ M = 0 := by apply ModuleCat.hom_ext; ext p <;> rfl

@[reassoc (attr := simp)]
theorem N_sq : N M ≫ N M = 0 := by apply ModuleCat.hom_ext; ext p <;> rfl

@[reassoc (attr := simp)]
theorem Q_sq : Q M ≫ Q M = 0 := by apply ModuleCat.hom_ext; ext p <;> rfl

/-- The two nilpotent operators commute and their product is nontrivial on suitable inputs. -/
theorem N_Q : N M ≫ Q M = Q M ≫ N M := by apply ModuleCat.hom_ext; ext p <;> rfl

@[reassoc (attr := simp)]
theorem inclusion_projection : inclusion M ≫ projection M = 0 := by
  apply ModuleCat.hom_ext; ext p <;> rfl

theorem projection_inclusion : projection M ≫ inclusion M = N M := by
  apply ModuleCat.hom_ext; ext p <;> rfl

@[reassoc]
theorem inclusion_Q : inclusion M ≫ Q M = τ M ≫ inclusion M := by
  apply ModuleCat.hom_ext; ext p <;> rfl

@[reassoc]
theorem Q_projection : Q M ≫ projection M = projection M ≫ τ M := by
  apply ModuleCat.hom_ext; ext p <;> rfl

@[reassoc (attr := simp)]
theorem N_projection : N M ≫ projection M = 0 := by
  apply ModuleCat.hom_ext; ext p <;> rfl

/-- The actual connective terms, with an unbounded four-coordinate tail. -/
def objects : ℕ → ModuleCat.{u} ℤ
  | 0 => ModuleCat.of ℤ (Fin 0 → M)
  | 1 => pair M
  | _ + 2 => quad M

/-- The actual differential uses 3 times the vertical nilpotent operator. -/
def differential : ∀ n : ℕ, objects M (n + 1) ⟶ objects M n
  | 0 => 0
  | 1 => (3 : ℤ) • projection M
  | _ + 2 => (3 : ℤ) • N M

/-- The signed horizontal operator, with the kernel-coordinate bottom term. -/
def operator : ∀ n : ℕ, objects M n ⟶ objects M (n + 1)
  | 0 => 0
  | 1 => -(τ M ≫ inclusion M)
  | n + 2 => ((-1 : ℤ) ^ n) • Q M

theorem differential_sq (n : ℕ) : differential M (n + 1) ≫ differential M n = 0 := by
  cases n with
  | zero => simp [differential]
  | succ n =>
    cases n with
    | zero => simp [differential, zsmul_comp, comp_zsmul, N_projection]
    | succ n => simp [differential, zsmul_comp, comp_zsmul, N_sq]

theorem operator_sq (n : ℕ) : operator M n ≫ operator M (n + 1) = 0 := by
  cases n with
  | zero => simp [operator]
  | succ n =>
    cases n with
    | zero =>
      simp only [operator, pow_zero, one_smul, neg_comp, Category.assoc]
      rw [inclusion_Q, ← Category.assoc, τ_sq, zero_comp, neg_zero]
    | succ n => simp [operator, zsmul_comp, comp_zsmul, Q_sq]

theorem operator_differential (n : ℕ) :
    operator M (n + 1) ≫ differential M (n + 1) +
      differential M n ≫ operator M n = 0 := by
  cases n with
  | zero =>
    simp [operator, differential, neg_comp, comp_zsmul, Category.assoc,
      inclusion_projection]
  | succ n =>
    cases n with
    | zero =>
      simp only [operator, differential, pow_zero, one_smul, comp_zsmul,
        zsmul_comp, comp_neg]
      have hc : projection M ≫ τ M ≫ inclusion M = Q M ≫ N M := by
        rw [← Q_projection_assoc, projection_inclusion]
      rw [hc]
      simp
    | succ n =>
      have hs : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by simp [pow_succ]
      simp only [operator, differential, hs, zsmul_comp, comp_zsmul, smul_smul]
      rw [← N_Q]
      have hc : (-((-1 : ℤ) ^ n)) * 3 = -(3 * (-1 : ℤ) ^ n) := by ring
      rw [hc, neg_smul, neg_add_cancel]

/-- The unbounded underlying chain complex. -/
def complex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  ChainComplex.of (objects M) (differential M) (differential_sq M)

/-- The actual mixed complex, including its nonzero signed B operator. -/
def mixed : MixedComplex (ModuleCat.{u} ℤ) where
  underlying := complex M
  B := operator M
  B_sq := operator_sq M
  B_b_zero := by simp [complex, ChainComplex.of_d, differential, operator]
  anticomm n := by
    simpa only [complex, ChainComplex.of_d] using operator_differential M n

@[simp]
theorem complex_d (n : ℕ) : (complex M).d (n + 1) n = differential M n := by
  simp only [complex, ChainComplex.of_d]

@[simp]
theorem mixed_B (n : ℕ) : (mixed M).B n = operator M n := rfl

/-- Coefficient maps act on the actual coordinate terms. -/
def coefficientComponent {M L : ModuleCat.{u} ℤ} (g : M ⟶ L) :
    ∀ n : ℕ, objects M n ⟶ objects L n
  | 0 => ModuleCat.ofHom
      { toFun p := fun i => g.hom (p i)
        map_add' := by intro p q; ext i; simp
        map_smul' := by intro r p; ext i; simp }
  | 1 => ModuleCat.ofHom
      { toFun p := (g.hom p.1, g.hom p.2)
        map_add' := by intro p q; ext <;> simp
        map_smul' := by intro r p; ext <;> simp }
  | _ + 2 => ModuleCat.ofHom
      { toFun p := ((g.hom p.1.1, g.hom p.1.2), (g.hom p.2.1, g.hom p.2.2))
        map_add' := by intro p q; ext <;> simp
        map_smul' := by intro r p; ext <;> simp }

theorem coefficient_differential {M L : ModuleCat.{u} ℤ} (g : M ⟶ L) (n : ℕ) :
    coefficientComponent g (n + 1) ≫ differential L n =
      differential M n ≫ coefficientComponent g n := by
  cases n with
  | zero => simp [differential]
  | succ n =>
    cases n with
    | zero => apply ModuleCat.hom_ext; ext p <;> simp [coefficientComponent, differential]
    | succ n => apply ModuleCat.hom_ext; ext p <;> simp [coefficientComponent, differential, N]

theorem coefficient_operator {M L : ModuleCat.{u} ℤ} (g : M ⟶ L) (n : ℕ) :
    coefficientComponent g n ≫ operator L n =
      operator M n ≫ coefficientComponent g (n + 1) := by
  cases n with
  | zero => simp [operator]
  | succ n =>
    cases n with
    | zero => apply ModuleCat.hom_ext; ext p <;> simp [coefficientComponent, operator, τ]
    | succ n => apply ModuleCat.hom_ext; ext p <;> simp [coefficientComponent, operator, Q]

/-- The coefficient map of the actual mixed complexes. -/
def coefficientMap {M L : ModuleCat.{u} ℤ} (g : M ⟶ L) : mixed M ⟶ mixed L where
  underlying := ChainComplex.ofHom (coefficientComponent g) (coefficient_differential g)
  comm_B' := coefficient_operator g

@[simp]
theorem coefficientMap_f {M L : ModuleCat.{u} ℤ} (g : M ⟶ L) (n : ℕ) :
    (coefficientMap g).underlying.f n = coefficientComponent g n := rfl

/-- The Bockstein coordinate model is functorial in its coefficient module. -/
def coefficientFunctor : ModuleCat.{u} ℤ ⥤ MixedComplex (ModuleCat.{u} ℤ) where
  obj M := mixed M
  map g := coefficientMap g
  map_id M := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => apply ModuleCat.hom_ext; ext p i; rfl
    | succ n =>
      cases n with
      | zero => apply ModuleCat.hom_ext; ext p <;> rfl
      | succ n => apply ModuleCat.hom_ext; ext p <;> rfl
  map_comp g h := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => apply ModuleCat.hom_ext; ext p i; rfl
    | succ n =>
      cases n with
      | zero => apply ModuleCat.hom_ext; ext p <;> rfl
      | succ n => apply ModuleCat.hom_ext; ext p <;> rfl

instance coefficientFunctor_additive : (coefficientFunctor.{u}).Additive where
  map_add g h := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | zero => apply ModuleCat.hom_ext; ext p i; rfl
    | succ n =>
      cases n with
      | zero => apply ModuleCat.hom_ext; ext p <;> rfl
      | succ n => apply ModuleCat.hom_ext; ext p <;> rfl

end MixedComplex.BocksteinModel
