/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Representing bilinear maps through a symmetric nondegenerate pairing

Let `pairing : V ≃ₗ[K] (V →ₗ[K] K)` be a symmetric perfect pairing on a vector space `V`,
that is, an isomorphism onto the full algebraic dual `V →ₗ[K] K` with `pairing v w = pairing w v`.
Every bilinear map `G : V → V → K` is represented by a unique endomorphism `g` with
`G v w = pairing (g v) w`, and `G` is symmetric and perfect (bijective onto that algebraic dual)
if and only if `g` is self-adjoint for the pairing and bijective.
-/

@[expose] public section

namespace LinearMap

/-- Through a symmetric perfect pairing, a bilinear map `G` is `pairing (g ·) ·` for a unique
endomorphism `g`, and `G` is symmetric and perfect (bijective onto the algebraic dual) iff
`g` is self-adjoint and bijective. -/
theorem existsUnique_apply_eq_pairing_and_symm_bijective_iff
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (pairing : V ≃ₗ[K] (V →ₗ[K] K))
    (pairing_symmetric : ∀ v w : V, pairing v w = pairing w v)
    (G : V →ₗ[K] (V →ₗ[K] K)) :
    ∃! g : V →ₗ[K] V,
      (∀ v w : V, G v w = pairing (g v) w) ∧
        (((∀ v w : V, G v w = G w v) ∧ Function.Bijective G) ↔
          ((∀ v w : V, pairing (g v) w = pairing v (g w)) ∧
            Function.Bijective g)) := by
  let g : V →ₗ[K] V := pairing.symm.toLinearMap.comp G
  have hrepr : ∀ v w : V, G v w = pairing (g v) w := by
    intro v w
    change G v w = pairing (pairing.symm (G v)) w
    exact congrArg (fun f : V →ₗ[K] K => f w)
      (pairing.apply_symm_apply (G v)).symm
  refine ⟨g, ?_, ?_⟩
  · refine ⟨hrepr, ?_⟩
    constructor
    · rintro ⟨hGsymm, hGbij⟩
      constructor
      · intro v w
        calc
          pairing (g v) w = G v w := (hrepr v w).symm
          _ = G w v := hGsymm v w
          _ = pairing (g w) v := hrepr w v
          _ = pairing v (g w) := pairing_symmetric (g w) v
      · constructor
        · intro x y hxy
          apply hGbij.1
          apply LinearMap.ext
          intro w
          calc
            G x w = pairing (g x) w := hrepr x w
            _ = pairing (g y) w := by rw [hxy]
            _ = G y w := (hrepr y w).symm
        · intro y
          rcases hGbij.2 (pairing y) with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          apply pairing.injective
          apply LinearMap.ext
          intro w
          calc
            pairing (g x) w = G x w := (hrepr x w).symm
            _ = pairing y w :=
              congrArg (fun q : V →ₗ[K] K => q w) hx
    · rintro ⟨hgsymm, hgbij⟩
      constructor
      · intro v w
        calc
          G v w = pairing (g v) w := hrepr v w
          _ = pairing v (g w) := hgsymm v w
          _ = pairing (g w) v := (pairing_symmetric (g w) v).symm
          _ = G w v := (hrepr w v).symm
      · constructor
        · intro x y hxy
          apply hgbij.1
          apply pairing.injective
          apply LinearMap.ext
          intro w
          calc
            pairing (g x) w = G x w := (hrepr x w).symm
            _ = G y w :=
              congrArg (fun q : V →ₗ[K] K => q w) hxy
            _ = pairing (g y) w := hrepr y w
        · intro f
          rcases hgbij.2 (pairing.symm f) with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          apply LinearMap.ext
          intro w
          calc
            G x w = pairing (g x) w := hrepr x w
            _ = pairing (pairing.symm f) w := by rw [hx]
            _ = f w :=
              congrArg (fun q : V →ₗ[K] K => q w)
                (pairing.apply_symm_apply f)
  · intro g' hg'
    apply LinearMap.ext
    intro v
    apply pairing.injective
    apply LinearMap.ext
    intro w
    calc
      pairing (g' v) w = G v w := (hg'.1 v w).symm
      _ = pairing (g v) w := hrepr v w
end LinearMap
