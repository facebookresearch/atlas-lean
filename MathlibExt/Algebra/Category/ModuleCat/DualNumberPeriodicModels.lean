/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.DualNumberCoinduction
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.CharP.Two

/-!
# Actual coefficient and differential maps for periodic coinduction

The coefficient functor is the kernel of epsilon on each original
dual-number module. On a coinduced module it identifies with the
original coefficient module by evaluation at one. The native adjunction
constructs the periodic differential, with pair coordinates
`(E x, x + E y)`, and the original complex differential `(0,T x)`.
These actual functor maps realize the two mapped bicomplex operators.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v

namespace ModuleCat.DualNumberCoinduction

variable (k : Type u) [Field k]

/-- Multiplication by the original dual-number epsilon. -/
def epsilonEnd (X : ModuleCat.{max u v} (Ring k)) : X ⟶ X :=
  ModuleCat.ofHom
    { toFun := fun x => epsilon k • x
      map_add' := fun x y => smul_add _ _ _
      map_smul' := fun r x => by rw [smul_smul, smul_smul, mul_comm (epsilon k) r] }

def epsilonLinear (X : ModuleCat.{max u v} (Ring k)) :
    (forget k).obj X →ₗ[k] (forget k).obj X :=
  ((forget k).map (epsilonEnd k X)).hom

@[simp]
theorem epsilonLinear_apply (X : ModuleCat.{max u v} (Ring k)) (x : X) :
    epsilonLinear k X x = epsilon k • x := rfl

theorem epsilonLinear_square_zero (X : ModuleCat.{max u v} (Ring k)) :
    (epsilonLinear k X).comp (epsilonLinear k X) = 0 := by
  apply LinearMap.ext
  intro x
  change epsilon k • (epsilon k • x) = 0
  rw [smul_smul, epsilon_mul_epsilon, zero_smul]

@[simp]
theorem epsilonLinear_naturality {X Y : ModuleCat.{max u v} (Ring k)}
    (f : X ⟶ Y) (x : X) :
    epsilonLinear k Y ((forget k).map f x) =
      (forget k).map f (epsilonLinear k X x) :=
  (f.hom.map_smul (epsilon k) x).symm

/-- The actual coefficient functor of epsilon-fixed vectors. -/
def fixedFunctor : ModuleCat.{max u v} (Ring k) ⥤ ModuleCat.{max u v} k where
  obj X := ModuleCat.of k (LinearMap.ker (epsilonLinear k X))
  map {X Y} f := ModuleCat.ofHom
    ((((forget k).map f).hom.comp (LinearMap.ker (epsilonLinear k X)).subtype).
      codRestrict (LinearMap.ker (epsilonLinear k Y)) (fun x => by
        change epsilon k • f x.val = 0
        rw [← f.hom.map_smul]
        have hx : epsilon k • x.val = 0 := x.property
        rw [hx, map_zero]))
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

instance fixedFunctor_additive : (fixedFunctor k).Additive where
  map_add f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl

/-- Fixed vectors retain exactness at the middle of an actual
short exact sequence, using monicity of its original first map. -/
theorem fixedFunctor_map_shortExact_exact
    (S : ShortComplex (ModuleCat.{max u v} (Ring k))) (hS : S.ShortExact) :
    (S.map (fixedFunctor k)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro y hy
  have hyval : S.g y.val = 0 := congrArg Subtype.val hy
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS.exact y.val hyval
  have he : epsilon k • x = 0 := by
    apply hS.moduleCat_injective_f
    calc
      S.f (epsilon k • x) = epsilon k • S.f x := S.f.hom.map_smul _ _
      _ = epsilon k • y.val := by rw [hx]
      _ = 0 := y.property
      _ = S.f 0 := (map_zero S.f.hom).symm
  refine ⟨⟨x, he⟩, ?_⟩
  apply Subtype.ext
  exact hx

theorem coinduced_fixed_first_zero (V : ModuleCat.{max u v} k)
    (x : (fixedFunctor k).obj (Coinduced k V)) : (coordinates k V x.val).1 = 0 := by
  have h := congrArg
    (fun g : (forget k).obj (Coinduced k V) => (coordinates k V g).2) x.property
  simpa only [epsilonLinear_apply, coordinates_epsilon, map_zero] using h

instance coinduction_additive : (coinduction k).Additive where
  map_add f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply (ModuleCat.CoextendScalars.equiv (scalarMap k) ((forget k).obj _)).injective
    apply LinearMap.ext
    intro r
    rfl

/-- Coinduction preserves actual exact sequences because the two
coefficient coordinates lift independently along their original maps. -/
theorem coinduction_map_exact
    (S : ShortComplex (ModuleCat.{max u v} (Ring k))) (hS : S.Exact) :
    (S.map (coinduction k)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).2
  intro g hg
  have hc := congrArg (coordinates k ((forget k).obj S.X₃)) hg
  have h₁ : S.g (coordinates k ((forget k).obj S.X₂) g).1 = 0 := by
    simpa only [coordinates_coinduction_map, map_zero] using congrArg Prod.fst hc
  have h₂ : S.g (coordinates k ((forget k).obj S.X₂) g).2 = 0 := by
    simpa only [coordinates_coinduction_map, map_zero] using congrArg Prod.snd hc
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS _ h₁
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS _ h₂
  refine ⟨(coordinates k ((forget k).obj S.X₁)).symm (x, y), ?_⟩
  apply (coordinates k ((forget k).obj S.X₂)).injective
  rw [coordinates_coinduction_map, LinearEquiv.apply_symm_apply]
  exact Prod.ext hx hy

instance coinduction_preservesFiniteLimits :
    CategoryTheory.Limits.PreservesFiniteLimits (coinduction k) := by
  have h := ((CategoryTheory.Functor.exact_tfae (coinduction k)).out 2 4).mp
    (coinduction_map_exact k)
  exact h.1

instance coinduction_preservesFiniteColimits :
    CategoryTheory.Limits.PreservesFiniteColimits (coinduction k) := by
  have h := ((CategoryTheory.Functor.exact_tfae (coinduction k)).out 2 4).mp
    (coinduction_map_exact k)
  exact h.2

/-- The actual coefficient functor on coinduction is the original
coefficient module, through its value at one. -/
def fixedCoinducedEquiv (V : ModuleCat.{max u v} k) :
    (fixedFunctor k).obj (Coinduced k V) ≃ₗ[k] V where
  toFun x := (coordinates k V x.val).2
  invFun y := ⟨(coordinates k V).symm (0, y), by
    change epsilon k • ((coordinates k V).symm (0, y) : Coinduced k V) = 0
    apply (coordinates k V).injective
    rw [coordinates_epsilon, LinearEquiv.apply_symm_apply, map_zero]
    rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply (coordinates k V).injective
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext (coinduced_fixed_first_zero k V x).symm rfl
  right_inv y := by
    change (coordinates k V ((coordinates k V).symm (0, y))).2 = y
    rw [LinearEquiv.apply_symm_apply]
  map_add' x y := by
    change (coordinates k V (x.val + y.val)).2 = _
    rw [map_add]
    rfl
  map_smul' a x := by
    change (coordinates k V (a • x.val)).2 = _
    rw [map_smul]
    rfl

@[simp]
theorem fixedCoinducedEquiv_map {V W : ModuleCat.{max u v} k}
    (f : V ⟶ W) (x : (fixedFunctor k).obj (Coinduced k V)) :
    fixedCoinducedEquiv k W
        ((fixedFunctor k).map ((ModuleCat.coextendScalars (scalarMap k)).map f) x) =
      f (fixedCoinducedEquiv k V x) := rfl

/-- The actual linear map used by the native restriction/coextension
adjunction to construct the periodic differential. -/
def periodicLinear (X : ModuleCat.{max u v} (Ring k)) :
    (forget k).obj ((coinduction k).obj X) →ₗ[k] (forget k).obj X :=
  ((LinearMap.fst k _ _).comp (coordinates k ((forget k).obj X)).toLinearMap) +
    (epsilonLinear k X).comp
      ((LinearMap.snd k _ _).comp (coordinates k ((forget k).obj X)).toLinearMap)

@[simp]
theorem periodicLinear_apply (X : ModuleCat.{max u v} (Ring k))
    (g : (coinduction k).obj X) :
    periodicLinear k X g = (coordinates k ((forget k).obj X) g).1 +
      epsilonLinear k X (coordinates k ((forget k).obj X) g).2 := rfl

/-- The periodic differential is a genuine original-ring morphism
constructed by the native adjunction. -/
def periodicDifferential (X : ModuleCat.{max u v} (Ring k)) :
    (coinduction k).obj X ⟶ (coinduction k).obj X :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (scalarMap k)
    (ModuleCat.ofHom (periodicLinear k X))

@[simp]
theorem coordinates_periodicDifferential (X : ModuleCat.{max u v} (Ring k))
    (g : (coinduction k).obj X) :
    coordinates k ((forget k).obj X) (periodicDifferential k X g) =
      (epsilonLinear k X (coordinates k ((forget k).obj X) g).1,
        (coordinates k ((forget k).obj X) g).1 +
          epsilonLinear k X (coordinates k ((forget k).obj X) g).2) := by
  apply Prod.ext
  · change periodicLinear k X (epsilon k • g) = _
    rw [periodicLinear_apply, coordinates_epsilon]
    simp
  · change periodicLinear k X ((1 : Ring k) • g) = _
    rw [one_smul, periodicLinear_apply]

/-- After the actual fixed-vector comparison, the periodic operator
is precisely epsilon on the original module. -/
theorem fixedCoinducedEquiv_periodicDifferential
    (X : ModuleCat.{max u v} (Ring k))
    (x : (fixedFunctor k).obj ((coinduction k).obj X)) :
    fixedCoinducedEquiv k ((forget k).obj X)
        ((fixedFunctor k).map (periodicDifferential k X) x) =
      epsilonLinear k X (fixedCoinducedEquiv k ((forget k).obj X) x) := by
  change (coordinates k ((forget k).obj X) (periodicDifferential k X x.val)).2 = _
  rw [coordinates_periodicDifferential]
  change (coordinates k ((forget k).obj X) x.val).1 +
    epsilonLinear k X (coordinates k ((forget k).obj X) x.val).2 = _
  rw [coinduced_fixed_first_zero, zero_add]
  rfl

/-- The original unbounded module differential is also supplied by
the native adjunction, with pair chart `(0,T a)`. -/
def originalDifferential (V : ModuleCat.{max u v} k) (T : V →ₗ[k] V) :
    Coinduced k V ⟶ Coinduced k V :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (scalarMap k)
    (ModuleCat.ofHom (T.comp ((LinearMap.fst k _ _).comp (coordinates k V).toLinearMap)))

@[simp]
theorem coordinates_originalDifferential (V : ModuleCat.{max u v} k)
    (T : V →ₗ[k] V) (g : Coinduced k V) :
    coordinates k V (originalDifferential k V T g) = (0, T (coordinates k V g).1) := by
  apply Prod.ext
  · change T (coordinates k V (epsilon k • g)).1 = 0
    rw [coordinates_epsilon]
    exact map_zero T
  · change T (coordinates k V ((1 : Ring k) • g)).1 = _
    rw [one_smul]

theorem originalDifferential_square_zero (V : ModuleCat.{max u v} k)
    (T : V →ₗ[k] V) : originalDifferential k V T ≫ originalDifferential k V T = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  apply (coordinates k V).injective
  simp only [coordinates_originalDifferential, map_zero]

/-- The complex has `Coinduced k V` in every integer degree, with
differential given in pair coordinates by `(0, T x)`. -/
def originalCochainComplex (V : ModuleCat.{max u v} k) (T : V →ₗ[k] V) :
    CochainComplex (ModuleCat.{max u v} (Ring k)) ℤ :=
  CochainComplex.of (fun _ => Coinduced k V)
    (fun _ => originalDifferential k V T) (fun _ => originalDifferential_square_zero k V T)

@[simp]
theorem originalCochainComplex_d_succ (V : ModuleCat.{max u v} k)
    (T : V →ₗ[k] V) (q : ℤ) :
    (originalCochainComplex k V T).d q (q + 1) = originalDifferential k V T :=
  CochainComplex.of_d _ _ q

/-- The actual term comparison for the mapped coinduction model. -/
def realizedTermEquiv (V : ModuleCat.{max u v} k) :
    (fixedFunctor k).obj ((coinduction k).obj (Coinduced k V)) ≃ₗ[k] V × V :=
  fixedCoinducedEquiv k ((forget k).obj (Coinduced k V)) ≪≫ₗ coordinates k V

theorem realized_augmentation (V : ModuleCat.{max u v} k)
    (x : (fixedFunctor k).obj (Coinduced k V)) :
    realizedTermEquiv k V ((fixedFunctor k).map (augmentation k (Coinduced k V)) x) =
      (0, fixedCoinducedEquiv k V x) := by
  change coordinates k V
    ((coordinates k ((forget k).obj (Coinduced k V))
      (augmentation k (Coinduced k V) x.val)).2) = _
  rw [coordinates_augmentation]
  change coordinates k V x.val = (0, (coordinates k V x.val).2)
  exact Prod.ext (coinduced_fixed_first_zero k V x) rfl

theorem realized_horizontal (V : ModuleCat.{max u v} k) (T : V →ₗ[k] V)
    (x : (fixedFunctor k).obj ((coinduction k).obj (Coinduced k V))) :
    realizedTermEquiv k V
        ((fixedFunctor k).map ((coinduction k).map (originalDifferential k V T)) x) =
      (0, T (realizedTermEquiv k V x).1) := by
  change coordinates k V
    (fixedCoinducedEquiv k ((forget k).obj (Coinduced k V))
      ((fixedFunctor k).map ((ModuleCat.coextendScalars (scalarMap k)).map
        ((forget k).map (originalDifferential k V T))) x)) = _
  rw [fixedCoinducedEquiv_map]
  exact coordinates_originalDifferential k V T _

theorem realized_vertical (V : ModuleCat.{max u v} k)
    (x : (fixedFunctor k).obj ((coinduction k).obj (Coinduced k V))) :
    realizedTermEquiv k V
        ((fixedFunctor k).map (periodicDifferential k (Coinduced k V)) x) =
      (0, (realizedTermEquiv k V x).1) := by
  change coordinates k V
    (fixedCoinducedEquiv k ((forget k).obj (Coinduced k V))
      ((fixedFunctor k).map (periodicDifferential k (Coinduced k V)) x)) = _
  rw [fixedCoinducedEquiv_periodicDifferential]
  exact coordinates_epsilon k V _

end ModuleCat.DualNumberCoinduction
