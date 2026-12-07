/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Nilpotence from an invariant submodule and the quotient

Let `f` be an endomorphism of a module `M` and `p` a submodule with `f p ⊆ p`. If the restriction
of `f` to `p` and the endomorphism of `M ⧸ p` induced by `f` are nilpotent, then so is `f`:

* `Module.End.isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ`.

This is the converse of Mathlib's `Module.End.isNilpotent.restrict` and
`Module.End.IsNilpotent.mapQ`. Applied to `f = g - 1` for an automorphism `g` stabilizing `p`, it
says that unipotence of `g` can be checked on `p` and on `M ⧸ p`.

Reference: B. Conrad, *Semistable reduction for abelian varieties*, seminar notes, Stanford,
http://math.stanford.edu/~conrad/mordellsem/Notes/L13.pdf: proof of Proposition 6.1, p. 22
(unipotence of an automorphism of a finite-dimensional vector space can be checked on the
successive quotients of a stable flag).
-/

@[expose] public section

namespace Module.End

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

-- Powers of a restriction are restrictions of powers.
private theorem coe_pow_restrict_apply {f : Module.End R M} {p : Submodule R M}
    (hp : ∀ x ∈ p, f x ∈ p) (k : ℕ) (x : p) : ((f.restrict hp ^ k) x : M) = (f ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, LinearMap.coe_restrict_apply, ih]

/-- **Nilpotence from an invariant submodule and the quotient.** Let `f` be an endomorphism of a
module `M` and `p` a submodule of `M` with `f p ⊆ p`. If the restriction of `f` to `p` and the
endomorphism `p.mapQ p f` of `M ⧸ p` are nilpotent, then `f` is nilpotent: if `f ^ a` vanishes on
`p` and `f ^ b` maps `M` into `p`, then `f ^ (a + b) = 0`.

For `f = g - 1`, with `g` an automorphism stabilizing `p`, this is the step of the proof of Conrad,
*Semistable reduction for abelian varieties*, Proposition 6.1, p. 22, that unipotence can be
checked on the successive quotients of a stable flag; there `M` is a finite-dimensional vector
space and unipotence is read off the characteristic polynomial, here `M` is any module. -/
theorem isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ {f : Module.End R M}
    {p : Submodule R M} (hp : ∀ x ∈ p, f x ∈ p) (h₁ : IsNilpotent (f.restrict hp))
    (h₂ : IsNilpotent (p.mapQ p f hp)) : IsNilpotent f := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨a + b, LinearMap.ext fun x => ?_⟩
  have hx : (f ^ b) x ∈ p := by
    have h := LinearMap.congr_fun hb (Submodule.Quotient.mk x)
    rw [← Submodule.mapQ_pow p hp b, Submodule.mapQ_apply, LinearMap.zero_apply,
      Submodule.Quotient.mk_eq_zero] at h
    exact h
  rw [pow_add, mul_apply_eq_comp, LinearMap.zero_apply,
    ← coe_pow_restrict_apply hp a ⟨_, hx⟩, ha, LinearMap.zero_apply, Submodule.coe_zero]

end Module.End
