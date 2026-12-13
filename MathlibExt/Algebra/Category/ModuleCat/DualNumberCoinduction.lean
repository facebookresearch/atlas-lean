/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Native dual-number coinduction coordinates

For `R = k[ε]/ε²`, native coextension of scalars is the module of
`k`-linear maps `R → V`. The coordinates `(g ε, g 1)` give the actual
pair model, with `ε(x,y) = (0,x)`. Coinduction is injective in every
dimension by the native restriction/coextension adjunction.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace ModuleCat.DualNumberCoinduction

variable (k : Type u) [Field k]

abbrev Ring := TrivSqZeroExt k k

abbrev scalarMap : k →+* Ring k := algebraMap k (Ring k)

def epsilon : Ring k := TrivSqZeroExt.inr 1

@[simp]
theorem epsilon_mul_epsilon : epsilon k * epsilon k = 0 := by
  simp [epsilon, TrivSqZeroExt.inr_mul_inr]

abbrev forget : ModuleCat.{max u v} (Ring k) ⥤ ModuleCat.{max u v} k :=
  ModuleCat.restrictScalars (scalarMap k)

abbrev Coinduced (V : ModuleCat.{max u v} k) : ModuleCat.{max u v} (Ring k) :=
  (ModuleCat.coextendScalars (scalarMap k)).obj V

abbrev BaseObject : ModuleCat.{max u v} k :=
  (forget k).obj (ModuleCat.of (Ring k) (Ring k))

@[simp]
theorem base_smul_fst (a : k) (r : BaseObject k) : (a • r).1 = a * r.1 := by
  change (scalarMap k a * r).fst = a * r.fst
  simp [scalarMap, TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul]

@[simp]
theorem base_smul_snd (a : k) (r : BaseObject k) : (a • r).2 = a * r.2 := by
  change (scalarMap k a * r).snd = a * r.snd
  simp [scalarMap, TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul]

/-- The actual restricted dual-number module has its two original
coordinate basis vectors. -/
theorem base_decomposition (r : BaseObject k) :
    r = r.1 • (1 : BaseObject k) + r.2 • (epsilon k : BaseObject k) := by
  apply Prod.ext
  · change r.1 = (r.1 • (1 : BaseObject k)).1 +
      (r.2 • (epsilon k : BaseObject k)).1
    rw [base_smul_fst, base_smul_fst]
    simp [epsilon]
  · change r.2 = (r.1 • (1 : BaseObject k)).2 +
      (r.2 • (epsilon k : BaseObject k)).2
    rw [base_smul_snd, base_smul_snd]
    simp [epsilon]

/-- The original dual-number action retains both scalar coordinates. -/
theorem ring_smul_decomposition (X : ModuleCat.{max u v} (Ring k))
    (r : Ring k) (x : X) :
    r • x = r.1 • (x : (forget k).obj X) +
      r.2 • (epsilon k • x : (forget k).obj X) := by
  have hr : r = scalarMap k r.1 + scalarMap k r.2 * epsilon k := by
    simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul, mul_one] using
      base_decomposition k (r : BaseObject k)
  change r • x = scalarMap k r.1 • x + scalarMap k r.2 • (epsilon k • x)
  rw [← smul_smul, ← add_smul, ← hr]

/-- The linear map determined by the two actual coinduction coordinates. -/
def fromCoordinates (V : ModuleCat.{max u v} k) (x : V × V) :
    BaseObject k →ₗ[k] V where
  toFun r := r.1 • x.2 + r.2 • x.1
  map_add' r s := by
    change (r.1 + s.1) • x.2 + (r.2 + s.2) • x.1 =
      (r.1 • x.2 + r.2 • x.1) + (s.1 • x.2 + s.2 • x.1)
    simp [add_smul, add_add_add_comm]
  map_smul' a r := by simp [mul_smul, smul_add]

/-- Restriction of the native coinduced scalar action agrees with
the original coefficient scalar action after evaluation. -/
theorem coinduced_k_smul_apply (V : ModuleCat.{max u v} k)
    (a : k) (g : (forget k).obj (Coinduced k V)) (r : Ring k) :
    (a • g) r = a • g r := by
  change ((scalarMap k a) • (g : Coinduced k V)) r = a • g r
  rw [ModuleCat.CoextendScalars.smul_apply]
  rw [mul_comm r (scalarMap k a)]
  simpa only [ModuleCat.restrictScalars.smul_def, smul_eq_mul] using
    (ModuleCat.CoextendScalars.equiv (scalarMap k) V g).map_smul a r

/-- The actual native coinduction object, restricted to `k`, is the
pair of its values at epsilon and at one. -/
def coordinates (V : ModuleCat.{max u v} k) :
    (forget k).obj (Coinduced k V) ≃ₗ[k] V × V where
  toFun g := (g (epsilon k), g 1)
  invFun x := (ModuleCat.CoextendScalars.equiv (scalarMap k) V).symm
    (fromCoordinates k V x)
  left_inv g := by
    apply (ModuleCat.CoextendScalars.equiv (scalarMap k) V).injective
    apply LinearMap.ext
    intro r
    change r.1 • g 1 + r.2 • g (epsilon k) = g r
    calc
      r.1 • g 1 + r.2 • g (epsilon k) =
          g (r.1 • (1 : BaseObject k) + r.2 • (epsilon k : BaseObject k)) := by
            rw [map_add, map_smul, map_smul]
      _ = g r := congrArg (fun s : BaseObject k => g s) (base_decomposition k r).symm
  right_inv x := by
    change (fromCoordinates k V x (epsilon k), fromCoordinates k V x 1) = x
    apply Prod.ext <;> simp [fromCoordinates, epsilon]
  map_add' g h := by apply Prod.ext <;> rfl
  map_smul' a g := by
    apply Prod.ext <;> exact coinduced_k_smul_apply k V a g _

@[simp]
theorem coordinates_epsilon (V : ModuleCat.{max u v} k) (g : Coinduced k V) :
    coordinates k V ((epsilon k) • g) = (0, (coordinates k V g).1) := by
  apply Prod.ext
  · change g (epsilon k * epsilon k) = 0
    rw [epsilon_mul_epsilon, map_zero]
  · change g ((1 : Ring k) * epsilon k) = g (epsilon k)
    rw [one_mul]

/-- The pair chart preserves the full original dual-number action. -/
@[simp]
theorem coordinates_ring_smul (V : ModuleCat.{max u v} k) (r : Ring k) (g : Coinduced k V) :
    coordinates k V (r • g) =
      (r.1 • (coordinates k V g).1,
        r.1 • (coordinates k V g).2 + r.2 • (coordinates k V g).1) := by
  rw [ring_smul_decomposition k (Coinduced k V) r g, map_add, map_smul, map_smul,
    coordinates_epsilon]
  apply Prod.ext <;> simp

/-- Native coextension maps apply the same original coefficient map
to both actual coordinates. -/
@[simp]
theorem coordinates_map {V W : ModuleCat.{max u v} k} (f : V ⟶ W)
    (g : Coinduced k V) :
    coordinates k W ((ModuleCat.coextendScalars (scalarMap k)).map f g) =
      (f (coordinates k V g).1, f (coordinates k V g).2) := rfl

/-- The coinduced object is injective without a finite-dimensional
restriction or an assumed injectivity field. -/
theorem coinduced_injective (V : ModuleCat.{max u v} k) :
    CategoryTheory.Injective (Coinduced k V) := by
  letI : Module.Injective k V := Module.injective_of_isSemisimpleRing k V
  letI : CategoryTheory.Injective V := Module.injective_object_of_injective_module k V
  exact (ModuleCat.restrictCoextendScalarsAdj (scalarMap k)).map_injective V inferInstance

/-- The original coinduction endofunctor of dual-number modules. -/
def coinduction : ModuleCat.{max u v} (Ring k) ⥤ ModuleCat.{max u v} (Ring k) :=
  forget k ⋙ ModuleCat.coextendScalars (scalarMap k)

@[simp]
theorem coordinates_coinduction_map {X Y : ModuleCat.{max u v} (Ring k)}
    (f : X ⟶ Y) (g : (coinduction k).obj X) :
    coordinates k ((forget k).obj Y) ((coinduction k).map f g) =
      ((forget k).map f (coordinates k ((forget k).obj X) g).1,
        (forget k).map f (coordinates k ((forget k).obj X) g).2) := rfl

/-- Its original augmentation is the native adjunction unit. -/
def augmentation (X : ModuleCat.{max u v} (Ring k)) : X ⟶ (coinduction k).obj X :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (scalarMap k)
    (𝟙 ((forget k).obj X))

@[simp]
theorem coordinates_augmentation (X : ModuleCat.{max u v} (Ring k)) (x : X) :
    coordinates k ((forget k).obj X) (augmentation k X x) =
      ((epsilon k) • x, x) := by
  apply Prod.ext <;>
    simp [coordinates, augmentation,
      ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction_hom_apply_apply]

/-- The unit is monic because its original value at one recovers its input. -/
theorem augmentation_mono (X : ModuleCat.{max u v} (Ring k)) :
    Mono (augmentation k X) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  have hc := congrArg (fun g => (coordinates k ((forget k).obj X) g).2) h
  simpa only [coordinates_augmentation] using hc

theorem augmentation_naturality {X Y : ModuleCat.{max u v} (Ring k)} (f : X ⟶ Y) :
    augmentation k X ≫ (coinduction k).map f = f ≫ augmentation k Y :=
  ((ModuleCat.RestrictionCoextensionAdj.unit' (scalarMap k)).naturality f).symm

end ModuleCat.DualNumberCoinduction
