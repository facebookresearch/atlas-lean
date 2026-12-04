/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.SeparatingElement
public import MathlibExt.RingTheory.TensorProduct.BaseChangeModule

/-!
# Non-isomorphic simple modules stay apart after extension of scalars

For an algebra `A` over a field `k`, two non-isomorphic simple `A`-modules `S` and `S'` of finite
dimension over `k`, and a commutative `k`-algebra `K`, for example a field extension of `k`, the
`K ⊗[k] A`-modules `K ⊗[k] S` and `K ⊗[k] S'` have no nonzero subquotient in common, so no
composition factor in common (`IsSimpleModule.subsingleton_of_surjective_baseChange`). The module
structures are those of `TensorProduct.BaseChange`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Lemma 2.2.6, p. 28, which takes `K` a field extension of `k` and assumes
  `K ⊗[k] S` and `K ⊗[k] S'` semisimple.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

/-- **Non-isomorphic simple modules stay apart after extension of scalars.** Let `A` be an algebra
over a field `k`, `S` and `S'` two non-isomorphic simple `A`-modules of finite dimension over `k`,
and `K` a commutative `k`-algebra, for example an extension field of `k`. Let `T` be a
`K ⊗[k] A`-module that is a quotient both of a submodule `Q` of `K ⊗[k] S` and of a submodule `Q'`
of `K ⊗[k] S'`, that is, a subquotient of both. Then `T = 0`. So `K ⊗[k] S` and `K ⊗[k] S'` have
no composition factor in common.

The proof takes `a ∈ A` acting as the identity on `S` and as `0` on `S'`
(`IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero`); then `1 ⊗ a` acts as the identity on
`K ⊗[k] S` and as `0` on `K ⊗[k] S'`, hence both as the identity and as `0` on `T`, the argument of
`Submodule.subsingleton_of_linearEquiv_of_smul_eq_self_of_smul_eq_zero`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Lemma 2.2.6, p. 28, which takes `K` a field extension of `k` and
assumes `K ⊗[k] S` and `K ⊗[k] S'` semisimple. -/
theorem IsSimpleModule.subsingleton_of_surjective_baseChange {k K A S S' T : Type*}
    [Field k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A] [AddCommGroup S] [Module A S]
    [Module k S] [IsScalarTower k A S] [FiniteDimensional k S] [IsSimpleModule A S]
    [AddCommGroup S'] [Module A S'] [Module k S'] [IsScalarTower k A S']
    [FiniteDimensional k S'] [IsSimpleModule A S'] (h : IsEmpty (S ≃ₗ[A] S'))
    [AddCommGroup T] [Module (K ⊗[k] A) T]
    {Q : Submodule (K ⊗[k] A) (K ⊗[k] S)} {Q' : Submodule (K ⊗[k] A) (K ⊗[k] S')}
    (f : Q →ₗ[K ⊗[k] A] T) (hf : Function.Surjective f) (f' : Q' →ₗ[K ⊗[k] A] T)
    (hf' : Function.Surjective f') :
    Subsingleton T := by
  obtain ⟨a, ha, ha'⟩ := IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero k h
  have h₁ : ∀ m : K ⊗[k] S, ((1 : K) ⊗ₜ[k] a) • m = m := fun m => by
    induction m using TensorProduct.inductionOn with
    | tmul c x => rw [TensorProduct.BaseChange.tmul_smul_tmul, one_mul, ha]
    | add u v hu hv => rw [smul_add, hu, hv]
  have h₂ : ∀ m : K ⊗[k] S', ((1 : K) ⊗ₜ[k] a) • m = 0 := fun m => by
    induction m using TensorProduct.inductionOn with
    | tmul c x => rw [TensorProduct.BaseChange.tmul_smul_tmul, ha', TensorProduct.tmul_zero]
    | add u v hu hv => rw [smul_add, hu, hv, add_zero]
  have hT : ∀ t : T, t = 0 := fun t => by
    obtain ⟨q, rfl⟩ := hf t
    obtain ⟨q', hq'⟩ := hf' (f q)
    have e₁ : ((1 : K) ⊗ₜ[k] a) • f q = f q := by
      rw [← map_smul]
      congr 1
      exact Subtype.ext (h₁ q)
    have e₂ : ((1 : K) ⊗ₜ[k] a) • f q = 0 := by
      rw [← hq', ← map_smul]
      have : ((1 : K) ⊗ₜ[k] a) • q' = 0 := Subtype.ext (h₂ q')
      rw [this, map_zero]
    rw [← e₁, e₂]
  exact ⟨fun t t' => by rw [hT t, hT t']⟩

end
