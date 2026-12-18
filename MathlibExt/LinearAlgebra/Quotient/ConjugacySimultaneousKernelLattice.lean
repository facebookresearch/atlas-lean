/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Simultaneous kernel lattices under actual linear conjugacy

An actual R-linear isomorphism c:M≅N intertwining endomorphisms transports
their kernels, power kernels and simultaneous kernel intersections. The ring
may be noncommutative; only actual R-linear maps and ordinary End products are
used. Empty families are included explicitly, so the theorem does not acquire
a Nonempty index premise from native map_iInf.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExt.RelationKernelLattice

universe uR vM vN uJ

variable {R : Type uR} [Ring R]
  {M : Type vM} [AddCommGroup M] [Module R M]
  {N : Type vN} [AddCommGroup N] [Module R N]

/-- **Actual R-linear conjugacy transports the original endomorphism kernel exactly.**
For an arbitrary Ring R, c:M≅ₗN and actual a:End_R M,b:End_R N with
c∘a=b∘c, the image of ker(a) under c is ker(b). Both inclusions use the
original kernel elements and the actual inverse c⁻¹; no expected kernel map is assumed.

Source: derived here.
-/
theorem conjugacy_kernel_image (c : M ≃ₗ[R] N) (a : Module.End R M)
    (b : Module.End R N) (h : c.toLinearMap.comp a = b.comp c.toLinearMap) :
    a.ker.map c.toLinearMap = b.ker := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change b (c x) = 0
    have ht := LinearMap.congr_fun h x
    change a x = 0 at hx
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hx, map_zero]
      using ht.symm
  · intro hy
    refine ⟨c.symm y, ?_, c.apply_symm_apply y⟩
    change a (c.symm y) = 0
    apply c.injective
    have ht := LinearMap.congr_fun h (c.symm y)
    change b y = 0 at hy
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, hy, map_zero] using ht

/-- **One actual intertwining square transports all ordinary powers.**
For the same arbitrary Ring R,c,a,b and h:c∘a=b∘c, induction on k gives
c∘aᵏ=bᵏ∘c. The native End product is ordinary composition, so no
commutativity or simultaneous diagonalization of a and b is required.

Source: derived here.
-/
theorem conjugacy_pow_square (c : M ≃ₗ[R] N) (a : Module.End R M)
    (b : Module.End R N) (h : c.toLinearMap.comp a = b.comp c.toLinearMap)
    (k : ℕ) : c.toLinearMap.comp (a ^ k) = (b ^ k).comp c.toLinearMap := by
  induction k with
  | zero => simp only [pow_zero, Module.End.one_eq_id, LinearMap.comp_id,
      LinearMap.id_comp]
  | succ k hk =>
      rw [pow_succ, pow_succ]
      change c.toLinearMap.comp ((a ^ k).comp a) =
        ((b ^ k).comp b).comp c.toLinearMap
      rw [LinearMap.comp_assoc, hk, ← LinearMap.comp_assoc, h,
        LinearMap.comp_assoc]

/-- **Actual conjugacy transports every original power kernel exactly.**
For h:c∘a=b∘c and k:ℕ, ker(aᵏ).map c=ker(bᵏ). The original power
square is earned by induction, then the exact original kernel-image theorem
applies. No nilpotence, flatness or expected power-kernel isomorphism is supplied.

Source: derived here.
-/
theorem conjugacy_power_kernel_image (c : M ≃ₗ[R] N) (a : Module.End R M)
    (b : Module.End R N) (h : c.toLinearMap.comp a = b.comp c.toLinearMap)
    (k : ℕ) : (a ^ k).ker.map c.toLinearMap = (b ^ k).ker :=
  conjugacy_kernel_image c (a ^ k) (b ^ k) (conjugacy_pow_square c a b h k)

/-- **Simultaneous original kernel intersections are transported, including an empty family.**
For any index type J, actual aⱼ,bⱼ and c with c∘aⱼ=bⱼ∘c for every j,
map c of ⋂ⱼker(aⱼ) equals ⋂ⱼker(bⱼ). An elementwise inverse proof
handles empty J directly; no finite or Nonempty index hypothesis is added.

Source: derived here.
-/
theorem conjugacy_simultaneous_kernel_image {J : Type uJ} (c : M ≃ₗ[R] N)
    (a : J → Module.End R M) (b : J → Module.End R N)
    (h : ∀ j, c.toLinearMap.comp (a j) = (b j).comp c.toLinearMap) :
    (⨅ j, (a j).ker).map c.toLinearMap = ⨅ j, (b j).ker := by
  apply Submodule.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Submodule.mem_iInf] at hx ⊢
    intro j
    have hj : c x ∈ (a j).ker.map c.toLinearMap := ⟨x, hx j, rfl⟩
    rwa [conjugacy_kernel_image c (a j) (b j) (h j)] at hj
  · intro hy
    refine ⟨c.symm y, ?_, c.apply_symm_apply y⟩
    rw [Submodule.mem_iInf] at hy ⊢
    intro j
    change (a j) (c.symm y) = 0
    apply c.injective
    have hj := LinearMap.congr_fun (h j) (c.symm y)
    have hz : (b j) y = 0 := hy j
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, hz, map_zero] using hj

/-- **The actual simultaneous kernel has its native restriction isomorphism.**
For arbitrary J and the same actual hⱼ, native ofSubmodules restricts c to
⋂ⱼker(aⱼ)≅ₗ⋂ⱼker(bⱼ). The exact image equality is earned above,
including the empty-family top submodule; no new kernel factory is introduced.

Source: derived here.
-/
def conjugacySimultaneousKernelIso {J : Type uJ} (c : M ≃ₗ[R] N)
    (a : J → Module.End R M) (b : J → Module.End R N)
    (h : ∀ j, c.toLinearMap.comp (a j) = (b j).comp c.toLinearMap) :
    (⨅ j, (a j).ker) ≃ₗ[R] (⨅ j, (b j).ker) :=
  c.ofSubmodules _ _ (conjugacy_simultaneous_kernel_image c a b h)

/-- **The simultaneous kernel restriction retains the original ambient element.**
For x in ⋂ⱼker(aⱼ), the underlying N element of the transported kernel
is c(x). This is the native actual submodule restriction characteristic,
so the result keeps the original coefficient carrier and representative.

Source: derived here.
-/
@[simp]
theorem conjugacySimultaneousKernelIso_value {J : Type uJ} (c : M ≃ₗ[R] N)
    (a : J → Module.End R M) (b : J → Module.End R N)
    (h : ∀ j, c.toLinearMap.comp (a j) = (b j).comp c.toLinearMap)
    (x : ⨅ j, (a j).ker) :
    (conjugacySimultaneousKernelIso c a b h x : N) = c x :=
  LinearEquiv.ofSubmodules_apply c _ x

end MathlibExt.RelationKernelLattice
