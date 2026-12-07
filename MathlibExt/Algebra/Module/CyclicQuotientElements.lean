/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Module elements as injective maps from cyclic quotients

For a module `M` over a ring `R`, the elements of `M` correspond bijectively to pairs `(K, f)` of
a left ideal `K` and an injective linear map `f : R ⧸ K → M`: the element `m` corresponds to its
annihilator `K = ker (r ↦ r • m)` together with the induced embedding `r + K ↦ r • m`, and the pair
`(K, f)` corresponds to `f 1`. The equivalence with these two properties is unique.
-/

@[expose] public section

namespace Module

/-- There is a unique equivalence between the elements of `M` and the pairs of a left ideal `K`
and an injective linear map `R ⧸ K → M` that sends `m` to its annihilator and the embedding
`r + K ↦ r • m`. -/
theorem existsUnique_equiv_injective_quotient_map
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    ∃! e :
        M ≃
          {p : (Σ K : Submodule R R, (R ⧸ K) →ₗ[R] M) //
            Function.Injective p.2},
      ∀ m : M,
        (e m).1.1 =
            LinearMap.ker (LinearMap.toSpanSingleton R M m) ∧
          ∀ r : R,
            (e m).1.2 (Submodule.Quotient.mk r) = r • m := by
  classical
  let P :=
    {p : (Σ K : Submodule R R, (R ⧸ K) →ₗ[R] M) //
      Function.Injective p.2}
  let value : P → M := fun p => p.1.2 (Submodule.Quotient.mk 1)
  have spec (p : P) :
      p.1.1 = LinearMap.ker (LinearMap.toSpanSingleton R M (value p)) ∧
        ∀ r : R, p.1.2 (Submodule.Quotient.mk r) = r • value p := by
    have hmap : ∀ r : R, p.1.2 (Submodule.Quotient.mk r) = r • value p := by
      intro r
      change p.1.2 (Submodule.Quotient.mk r) =
        r • p.1.2 (Submodule.Quotient.mk 1)
      rw [← map_smul]
      congr 1
      simpa using (Submodule.Quotient.mk_smul (p.1.1) r (1 : R))
    refine ⟨?_, hmap⟩
    apply Submodule.ext
    intro r
    rw [LinearMap.mem_ker]
    change (r ∈ p.1.1 ↔ r • value p = 0)
    rw [← hmap r]
    constructor
    · intro hr
      rw [(Submodule.Quotient.mk_eq_zero (p := p.1.1)).mpr hr, map_zero]
    · intro hr
      apply (Submodule.Quotient.mk_eq_zero (p := p.1.1)).mp
      apply p.2
      simpa using hr
  have hvalue : Function.Bijective value := by
    constructor
    · intro p q hpq
      rcases p with ⟨⟨K, f⟩, hf⟩
      rcases q with ⟨⟨L, g⟩, hg⟩
      change f (Submodule.Quotient.mk 1) = g (Submodule.Quotient.mk 1) at hpq
      have hp := spec ⟨⟨K, f⟩, hf⟩
      have hq := spec ⟨⟨L, g⟩, hg⟩
      change K = LinearMap.ker (LinearMap.toSpanSingleton R M (f (Submodule.Quotient.mk 1))) ∧
        _ at hp
      change L = LinearMap.ker (LinearMap.toSpanSingleton R M (g (Submodule.Quotient.mk 1))) ∧
        _ at hq
      have hK : K = L := by rw [hp.1, hq.1, hpq]
      subst L
      congr 2
      apply LinearMap.ext
      intro x
      obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ x
      change f (Submodule.Quotient.mk r) = g (Submodule.Quotient.mk r)
      rw [hp.2 r, hq.2 r]
      change r • f (Submodule.Quotient.mk 1) = r • g (Submodule.Quotient.mk 1)
      rw [hpq]
    · intro m
      let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
      let g : (R ⧸ LinearMap.ker f) →ₗ[R] M :=
        (LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap
      have hg : Function.Injective g := by
        intro x y hxy
        apply f.quotKerEquivRange.injective
        apply Subtype.ext
        exact hxy
      let p : P := ⟨⟨LinearMap.ker f, g⟩, hg⟩
      refine ⟨p, ?_⟩
      simp [value, p, g, f]
  let b : P ≃ M := Equiv.ofBijective value hvalue
  let e : M ≃ P := b.symm
  have hevalue (m : M) : value (e m) = m := by
    exact b.apply_symm_apply m
  refine ⟨e, ?_, ?_⟩
  · intro m
    have h := spec (e m)
    constructor
    · simpa [hevalue m] using h.1
    · intro r
      simpa [hevalue m] using h.2 r
  · intro e' he'
    apply Equiv.ext
    intro m
    apply hvalue.1
    rw [hevalue m]
    have h := (he' m).2 1
    simpa [value] using h
end Module
