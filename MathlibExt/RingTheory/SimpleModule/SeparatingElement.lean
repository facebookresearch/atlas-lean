/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# An element separating two simple modules

* `IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero`: for an algebra `A` over a field `k` and
  two non-isomorphic simple `A`-modules `S`, `S'` of finite dimension over `k`, some `a ∈ A` acts as
  the identity on `S` and as `0` on `S'`;
* `Submodule.subsingleton_of_linearEquiv_of_smul_eq_self_of_smul_eq_zero`: an element acting as the
  identity on one module and as `0` on another separates their subquotients: an isomorphism between
  a subquotient of the first and one of the second forces the first to be zero.

These are the two inputs of the separation of non-isomorphic simple modules under extension of
scalars, in the proof of the Brauer–Nesbitt theorem.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Proposition 2.1.19, pp. 24–25, and Lemma 2.1.22, p. 25.
-/

@[expose] public section

set_option autoImplicit false

/-- **An element acting as the identity on one simple module and as zero on another.** Let `A` be an
algebra over a field `k` and `S`, `S'` two non-isomorphic simple `A`-modules of finite dimension
over `k`. Then some `a ∈ A` acts as the identity on `S` and as `0` on `S'`.

The proof applies Jacobson's density theorem to the map that is the identity on `S` and `0` on
`S'`, which commutes with every `A`-endomorphism of `S × S'` since there are no nonzero `A`-linear
maps between `S` and `S'`. Wiese obtains the element as a central idempotent of the semisimple
image of `A` in `End_k(S ⊕ S')`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Proposition 2.1.19, pp. 24–25, and Lemma 2.1.22, p. 25. -/
theorem IsSimpleModule.exists_smul_eq_self_and_smul_eq_zero (k : Type*) {A S S' : Type*}
    [Field k] [Ring A] [Algebra k A] [AddCommGroup S] [Module A S] [Module k S]
    [IsScalarTower k A S] [FiniteDimensional k S] [IsSimpleModule A S] [AddCommGroup S']
    [Module A S'] [Module k S'] [IsScalarTower k A S'] [FiniteDimensional k S']
    [IsSimpleModule A S'] (h : IsEmpty (S ≃ₗ[A] S')) :
    ∃ a : A, (∀ x : S, a • x = x) ∧ ∀ y : S', a • y = 0 := by
  classical
  -- the `A`-linear maps between `S` and `S'` vanish
  have h₁ : ∀ g : S →ₗ[A] S', g = 0 := fun g =>
    (LinearMap.bijective_or_eq_zero g).resolve_left fun hb =>
      h.false (LinearEquiv.ofBijective g hb)
  have h₂ : ∀ g : S' →ₗ[A] S, g = 0 := fun g =>
    (LinearMap.bijective_or_eq_zero g).resolve_left fun hb =>
      h.false (LinearEquiv.ofBijective g hb).symm
  -- the projection to `S`, as an endomorphism over the `A`-endomorphisms of `S × S'`
  let F : (S × S') →+ (S × S') :=
    { toFun := fun m => (m.1, 0)
      map_zero' := rfl
      map_add' := fun m m' => by simp }
  have hF : ∀ g : Module.End A (S × S'), ∀ m, F (g m) = g (F m) := by
    intro g m
    have e₁ : ∀ x : S, (g (x, 0)).2 = 0 := fun x => by
      have := congrArg (fun φ : S →ₗ[A] S' => φ x)
        (h₁ (LinearMap.snd A S S' ∘ₗ g ∘ₗ LinearMap.inl A S S'))
      simpa using this
    have e₂ : ∀ y : S', (g (0, y)).1 = 0 := fun y => by
      have := congrArg (fun φ : S' →ₗ[A] S => φ y)
        (h₂ (LinearMap.fst A S S' ∘ₗ g ∘ₗ LinearMap.inr A S S'))
      simpa using this
    have hm : m = (m.1, 0) + (0, m.2) := by simp
    simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    conv_lhs => rw [hm, map_add]
    ext
    · simp [e₂]
    · simp [e₁]
  let f : Module.End (Module.End A (S × S')) (S × S') :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun g m => hF g m }
  -- `S × S'` is semisimple
  have : IsSemisimpleModule A (S × S') := by
    have h := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl A S S'))
      (IsSemisimpleModule.range (LinearMap.inr A S S'))
    rw [LinearMap.sup_range_inl_inr] at h
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  -- density on a `k`-basis
  let b := Module.finBasis k (S × S')
  obtain ⟨a, ha⟩ := jacobson_density f (Finset.univ.image b)
  have hall : ∀ m, a • m = F m := by
    let g₁ : (S × S') →ₗ[k] (S × S') := DistribSMul.toLinearMap k (S × S') a
    let g₂ : (S × S') →ₗ[k] (S × S') :=
      { toFun := F
        map_add' := F.map_add
        map_smul' := fun c m => by
          have := hF (algebraMap k (Module.End A (S × S')) c) m
          simpa [Algebra.algebraMap_eq_smul_one] using this }
    have : g₁ = g₂ := b.ext fun i =>
      (ha (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
    exact fun m => congrArg (fun g : (S × S') →ₗ[k] (S × S') => g m) this
  refine ⟨a, fun x => ?_, fun y => ?_⟩
  · simpa [F] using congrArg Prod.fst (hall (x, 0))
  · simpa [F] using congrArg Prod.snd (hall (0, y))

/-- **An element acting as the identity on one module and as zero on another separates their
subquotients.** Let `B` be a ring, `M` and `M'` two `B`-modules and `b ∈ B` acting as the identity
on `M` and as `0` on `M'`. If a subquotient `Q / P` of `M` is isomorphic to a subquotient
`Q' / P'` of `M'`, then `Q / P` is zero. This implies that `M` and `M'` have no composition factor
in common (not proved here). -/
theorem Submodule.subsingleton_of_linearEquiv_of_smul_eq_self_of_smul_eq_zero {B M M' : Type*}
    [Ring B] [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M'] (b : B)
    (hb : ∀ x : M, b • x = x) (hb' : ∀ y : M', b • y = 0) {P Q : Submodule B M}
    {P' Q' : Submodule B M'}
    (e : (↥Q ⧸ P.comap Q.subtype) ≃ₗ[B] (↥Q' ⧸ P'.comap Q'.subtype)) :
    Subsingleton (↥Q ⧸ P.comap Q.subtype) := by
  refine ⟨fun u v => ?_⟩
  have hid : ∀ w : ↥Q ⧸ P.comap Q.subtype, b • w = w := fun w => by
    induction w using Submodule.Quotient.induction_on with
    | H x =>
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      exact Subtype.ext (hb x)
  have hzero : ∀ w : ↥Q' ⧸ P'.comap Q'.subtype, b • w = 0 := fun w => by
    induction w using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_zero]
      congr 1
      exact Subtype.ext (hb' y)
  have h0 : ∀ w : ↥Q ⧸ P.comap Q.subtype, w = 0 := fun w => by
    rw [← hid w]
    apply e.injective
    rw [map_smul, hzero, map_zero]
  rw [h0 u, h0 v]

end
