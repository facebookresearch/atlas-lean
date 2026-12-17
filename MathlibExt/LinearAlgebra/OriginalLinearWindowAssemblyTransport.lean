/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Pi

/-!
# Actual linear window-system inverses and term assembly

All original term modules, window modules, cut maps and bond maps are supplied
linear data. An actual total and window isomorphism commuting with cuts and bonds
transports term assembly by pulling each target family through the native
window inverse, assembling in the original source, and mapping the resulting
source term. No cycle lift or expected target assembly is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace LinearMap

universe uR u v

variable {R : Type uR} [Ring R]
    {T : Type u} [AddCommGroup T] [Module R T]
    {T' : Type v} [AddCommGroup T'] [Module R T']
    {W : ℕ → Type u} [∀ r, AddCommGroup (W r)] [∀ r, Module R (W r)]
    {W' : ℕ → Type v} [∀ r, AddCommGroup (W' r)] [∀ r, Module R (W' r)]
    (q : ∀ r, T →ₗ[R] W r) (q' : ∀ r, T' →ₗ[R] W' r)
    (b : ∀ r, W (r + 1) →ₗ[R] W r) (b' : ∀ r, W' (r + 1) →ₗ[R] W' r)

/-- **Original compatible term families.**

The supplied window term values satisfy \(b_r(x_{r+1})=x_r\).

Source: derived here.
-/
def CompatibleLinearWindowTerms (x : ∀ r, W r) : Prop := ∀ r, b r (x (r + 1)) = x r

/-- **Original linear term-assembly condition.**

Every actual compatible window family is the family of cuts \(q_r(z)\)
of an original source term \(z\in T\).

Source: derived here.
-/
def HasOriginalLinearWindowAssembly : Prop :=
  ∀ x : ∀ r, W r, CompatibleLinearWindowTerms b x → ∃ z : T, ∀ r, q r z = x r

/-- **Actual inverse cut square.**

For actual \(e:T\simeq T'\), \(e_r:W_r\simeq W'_r\), and
\(e_r(q_rz)=q'_r(ez)\), the inverse satisfies
\(q_r(e^{-1}z')=e_r^{-1}(q'_rz')\).

Source: derived here.
-/
theorem windowInverse_cut (e : T ≃ₗ[R] T') (ew : ∀ r, W r ≃ₗ[R] W' r)
    (hq : ∀ r z, ew r (q r z) = q' r (e z)) (r : ℕ) (z : T') :
    q r (e.symm z) = (ew r).symm (q' r z) := by
  apply (ew r).injective
  rw [hq, e.apply_symm_apply, (ew r).apply_symm_apply]

/-- **Actual inverse bonding square.**

For \(e_r(b_rx)=b'_r(e_{r+1}x)\), the original inverse maps satisfy
\(b_r(e_{r+1}^{-1}x')=e_r^{-1}(b'_rx')\).

Source: derived here.
-/
theorem windowInverse_bond (ew : ∀ r, W r ≃ₗ[R] W' r)
    (hb : ∀ r x, ew r (b r x) = b' r (ew (r + 1) x)) (r : ℕ) (x : W' (r + 1)) :
    b r ((ew (r + 1)).symm x) = (ew r).symm (b' r x) := by
  apply (ew r).injective
  rw [hb, (ew (r + 1)).apply_symm_apply, (ew r).apply_symm_apply]

/-- **Actual inverses preserve compatible window term families.**

A compatible target family \(x'_r\) pulls back to the compatible original
family \(e_r^{-1}x'_r\) through the actual inverse bonding square.

Source: derived here.
-/
theorem windowInverse_compatible (ew : ∀ r, W r ≃ₗ[R] W' r)
    (hb : ∀ r x, ew r (b r x) = b' r (ew (r + 1) x))
    (x : ∀ r, W' r) (hx : CompatibleLinearWindowTerms b' x) :
    CompatibleLinearWindowTerms b (fun r => (ew r).symm (x r)) := by
  intro r
  rw [windowInverse_bond b b' ew hb, hx r]

/-- **Term assembly transports through actual commuting window isomorphisms.**

If the source actual cuts assemble all compatible families, then the target
cuts do too. The target term is \(e(z)\) for the original assembled term.

Source: derived here.
-/
theorem originalLinearWindowAssembly_of_equiv
    (e : T ≃ₗ[R] T') (ew : ∀ r, W r ≃ₗ[R] W' r)
    (hq : ∀ r z, ew r (q r z) = q' r (e z))
    (hb : ∀ r x, ew r (b r x) = b' r (ew (r + 1) x))
    (ha : HasOriginalLinearWindowAssembly q b) :
    HasOriginalLinearWindowAssembly q' b' := by
  intro x hx
  obtain ⟨z, hz⟩ := ha (fun r => (ew r).symm (x r))
    (windowInverse_compatible b b' ew hb x hx)
  refine ⟨e z, ?_⟩
  intro r
  rw [← hq, hz r, (ew r).apply_symm_apply]

/-- **Original joint zero detection transports through the actual inverse cut square.**

If original cuts \(q_r\) jointly detect zero, actual commuting total/window
isomorphisms give the same property for the target cuts \(q'_r\).

Source: derived here.
-/
theorem originalLinearWindowZeroDetection_of_equiv
    (e : T ≃ₗ[R] T') (ew : ∀ r, W r ≃ₗ[R] W' r)
    (hq : ∀ r z, ew r (q r z) = q' r (e z))
    (hd : ∀ z : T, (∀ r, q r z = 0) → z = 0) :
    ∀ z : T', (∀ r, q' r z = 0) → z = 0 := by
  intro z hz
  have he : e.symm z = 0 := hd _ (fun r => by
    rw [windowInverse_cut q q' e ew hq, hz r, map_zero])
  have h := congrArg e he
  simpa only [e.apply_symm_apply, map_zero] using h

end LinearMap
