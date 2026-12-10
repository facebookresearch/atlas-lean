/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.Completion
public import MathlibExt.Algebra.Homology.CountableRoos.FiniteStages
public import MathlibExt.LinearAlgebra.FiniteBranchBackwardLifts
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero native adjacent completion obstruction

A root in every finite power image maps to zero in every actual finite
quotient. If it has no compatible infinite backward chain, its original
tail-cokernel boundary is nonzero. The native inverse-cycle obstruction
therefore gives a nonzero element of the actual adjacent kernel.

The concrete binary-field client reuses the finite-branch linear map and
its established finite lifts. The new conclusion is about its native
limit, completion, cokernel and adjacent-kernel maps. It does not assert
that this tower is a particular Cartan–Eilenberg model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

universe u v

namespace ModuleCat.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

abbrev RootLine (x : V) := Submodule.span k ({x} : Set V)

def rootLineInclusion (x : V) : ModuleCat.of k (RootLine x) ⟶ ModuleCat.of k V :=
  ModuleCat.ofHom (RootLine x).subtype

theorem rootLine_le_powerRange (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) (n : ℕ) : RootLine x ≤ powerRange ρ n := by
  apply Submodule.span_le.mpr
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact hx n

theorem rootLine_connecting_completion (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) :
    rootLineInclusion x ≫ connecting ρ ≫ completion ρ = 0 := by
  apply limit.hom_ext
  intro j
  cases j with
  | op n =>
      rw [Category.assoc, Category.assoc, completion_π]
      ext a
      change finiteProjection ρ n (boundary ρ a.val) = 0
      rw [finiteProjection_boundary]
      exact Submodule.Quotient.eq_zero_iff_mem.mpr
        (rootLine_le_powerRange ρ x hx (n + 1) a.property)

theorem rootLine_connecting_inverse (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) :
    rootLineInclusion x ≫ (connecting ρ ≫ (completionShortComplex ρ).g) = 0 := by
  let j := ModuleCat.ofHom (completion ρ).hom.range.subtype
  letI : Mono j := (ModuleCat.mono_iff_injective j).mpr Subtype.val_injective
  apply (cancel_mono j).1
  rw [Category.assoc, Category.assoc, completionShortComplex_image_inclusion,
    rootLine_connecting_completion ρ x hx, zero_comp]

def rootToInverseCycles (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) :
    ModuleCat.of k (RootLine x) ⟶ InverseCycles ρ :=
  kernel.lift _ (rootLineInclusion x) (rootLine_connecting_inverse ρ x hx)

@[reassoc]
theorem rootToInverseCycles_ι (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) :
    rootToInverseCycles ρ x hx ≫
        kernel.ι (connecting ρ ≫ (completionShortComplex ρ).g) =
      rootLineInclusion x := kernel.lift_ι _ _ _

def rootObstruction (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) :
    ModuleCat.of k (RootLine x) ⟶ AdjacentKernel ρ :=
  rootToInverseCycles ρ x hx ≫ (obstructionShortComplex ρ).g

/-- The nonzero original boundary is retained after the actual kernel
inclusions; finite quotient vanishing does not erase it. -/
@[reassoc]
theorem rootObstruction_projection (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n) :
    rootObstruction ρ x hx ≫ kernel.ι (adjacentCompletion ρ) ≫
        (completionShortComplex ρ).f =
      rootLineInclusion x ≫ connecting ρ := by
  simp only [rootObstruction, Category.assoc, obstruction_projection,
    rootToInverseCycles_ι_assoc]

theorem rootObstruction_ne_zero (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n)
    (hno : ¬ ∃ a : Sequences V, a 0 = x ∧ ∀ n, ρ (a (n + 1)) = a n) :
    rootObstruction ρ x hx ≠ 0 := by
  intro hz
  have hb : rootLineInclusion x ≫ connecting ρ = 0 := by
    have h := congrArg
      (fun f => f ≫ kernel.ι (adjacentCompletion ρ) ≫ (completionShortComplex ρ).f) hz
    simpa only [rootObstruction_projection, zero_comp] using h
  let x₀ : RootLine x := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  have hboundary : boundary ρ x = 0 := by
    have h := congrArg (fun f => f x₀) hb
    simpa only [rootLineInclusion, connecting, ModuleCat.comp_apply,
      ModuleCat.ofHom_apply, ModuleCat.zero_apply, x₀] using h
  exact hno ((boundary_eq_zero_iff ρ x).mp hboundary)

theorem adjacentKernel_not_isZero_of_finite_root (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n)
    (hno : ¬ ∃ a : Sequences V, a 0 = x ∧ ∀ n, ρ (a (n + 1)) = a n) :
    ¬ IsZero (AdjacentKernel ρ) := by
  intro h
  exact rootObstruction_ne_zero ρ x hx hno (h.eq_of_tgt _ 0)

/-- The actual completion morphism fails to be monic, witnessed by the
same original nonzero first-coordinate boundary. -/
theorem completion_not_mono_of_finite_root (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n)
    (hno : ¬ ∃ a : Sequences V, a 0 = x ∧ ∀ n, ρ (a (n + 1)) = a n) :
    ¬ Mono (completion ρ) := by
  intro hmono
  letI : Mono (completion ρ) := hmono
  have hb : rootLineInclusion x ≫ connecting ρ = 0 := by
    apply (cancel_mono (completion ρ)).1
    rw [Category.assoc, rootLine_connecting_completion ρ x hx, zero_comp]
  let x₀ : RootLine x := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  have hboundary : boundary ρ x = 0 := by
    have h := congrArg (fun f => f x₀) hb
    simpa only [rootLineInclusion, connecting, ModuleCat.comp_apply,
      ModuleCat.ofHom_apply, ModuleCat.zero_apply, x₀] using h
  exact hno ((boundary_eq_zero_iff ρ x).mp hboundary)

/-- The comparison to the inverse limit of actual finite cokernels is
also nonmonic, through the original native cokernel projection charts. -/
theorem nativeFiniteCokernelCompletion_not_mono_of_finite_root (ρ : V →ₗ[k] V) (x : V)
    (hx : ∀ n, x ∈ powerRange ρ n)
    (hno : ¬ ∃ a : Sequences V, a 0 = x ∧ ∀ n, ρ (a (n + 1)) = a n) :
    ¬ Mono (nativeFiniteCokernelCompletion ρ) := by
  intro hmono
  letI : Mono (nativeFiniteCokernelCompletion ρ) := hmono
  have h : Mono ((tailDifferenceCokernelIso ρ).hom ≫ completion ρ) := by
    rw [← nativeFiniteCokernelCompletion_chart]
    infer_instance
  letI : Mono ((tailDifferenceCokernelIso ρ).hom ≫ completion ρ) := h
  have h' : Mono (completion ρ) := by
    have heq : completion ρ = (tailDifferenceCokernelIso ρ).inv ≫
        ((tailDifferenceCokernelIso ρ).hom ≫ completion ρ) := by
      simp only [Iso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  exact completion_not_mono_of_finite_root ρ x hx hno h'

end ModuleCat.CountableRoos

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- The already-constructed finite lifts supply actual power-range
witnesses for the new completion obstruction. -/
theorem root_mem_powerRange (a : k) (n : ℕ) :
    root k a ∈ LinearMap.CountableRoos.powerRange (step k) n := by
  refine ⟨finiteLift k n a (Fin.last n), ?_⟩
  exact (LinearMap.CountableRoos.finiteBackwardChain_pow (step k) n
    (finiteLift k n a) (finiteLift_step k n a)).trans (finiteLift_zero k n a)

theorem root_boundary_ne_zero (a : k) (ha : a ≠ 0) :
    LinearMap.CountableRoos.boundary (step k) (root k a) ≠ 0 := by
  intro h
  exact (finite_lifts_without_infinite_lift k a ha).2
    ((LinearMap.CountableRoos.boundary_eq_zero_iff (step k) (root k a)).mp h)

/-- The genuine adjacent kernel is nonzero for the original finite-branch
map; no limit comparison or desired cokernel isomorphism is supplied. -/
theorem root_adjacentKernel_not_isZero (a : k) (ha : a ≠ 0) :
    ¬ IsZero (ModuleCat.CountableRoos.AdjacentKernel (step k)) :=
  ModuleCat.CountableRoos.adjacentKernel_not_isZero_of_finite_root
    (step k) (root k a) (root_mem_powerRange k a)
    (finite_lifts_without_infinite_lift k a ha).2

/-- The chosen native inverse limit of the actual module tower is zero. -/
theorem native_inverseLimit_isZero :
    IsZero (limit (ModuleCat.CountableRoos.tower (step k))) := by
  have hker : IsZero (ModuleCat.of k (LinearMap.CountableRoos.difference (step k)).ker) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    ext x
    apply Subtype.ext
    funext n
    have hx : ∀ m, step k (x.val (m + 1)) = x.val m := by
      intro m
      exact (sub_eq_zero.mp (congrFun x.property m)).symm
    exact backwardChain_zero k x.val hx n
  exact hker.of_iso (ModuleCat.CountableRoos.limitCyclesIso (step k))

/-- The actual-cycle inclusion fails to be invertible in the earned native
short exact obstruction sequence. This is not a claim about an arbitrary filtration. -/
theorem root_actualToInverse_not_isIso (a : k) (ha : a ≠ 0) :
    ¬ IsIso (ModuleCat.CountableRoos.obstructionShortComplex (step k)).f := by
  intro h
  exact root_adjacentKernel_not_isZero k a ha
    ((ModuleCat.CountableRoos.obstructionShortComplex_shortExact (step k)).isIso_f_iff.mp h)

end LinearMap.FiniteBranchBackwardLifts

namespace ModuleCat.CountableRoos.BinaryRoot

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Space := LinearMap.FiniteBranchBackwardLifts.Space (ZMod 2)

def step : Space →ₗ[ZMod 2] Space := LinearMap.FiniteBranchBackwardLifts.step (ZMod 2)

def root : Space := LinearMap.FiniteBranchBackwardLifts.root (ZMod 2) 1

theorem root_boundary_ne_zero : LinearMap.CountableRoos.boundary step root ≠ 0 :=
  LinearMap.FiniteBranchBackwardLifts.root_boundary_ne_zero (ZMod 2) 1 one_ne_zero

theorem adjacentKernel_not_isZero : ¬ IsZero (AdjacentKernel step) :=
  LinearMap.FiniteBranchBackwardLifts.root_adjacentKernel_not_isZero (ZMod 2) 1 one_ne_zero

theorem actualToInverse_not_isIso : ¬ IsIso (obstructionShortComplex step).f :=
  LinearMap.FiniteBranchBackwardLifts.root_actualToInverse_not_isIso (ZMod 2) 1 one_ne_zero

theorem native_inverseLimit_isZero : IsZero (limit (tower step)) :=
  LinearMap.FiniteBranchBackwardLifts.native_inverseLimit_isZero (ZMod 2)

theorem nativeFiniteCokernelCompletion_not_mono :
    ¬ Mono (nativeFiniteCokernelCompletion step) :=
  nativeFiniteCokernelCompletion_not_mono_of_finite_root step root
    (LinearMap.FiniteBranchBackwardLifts.root_mem_powerRange (ZMod 2) 1)
    (LinearMap.FiniteBranchBackwardLifts.finite_lifts_without_infinite_lift
      (ZMod 2) 1 one_ne_zero).2

end ModuleCat.CountableRoos.BinaryRoot
