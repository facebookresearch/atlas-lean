/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.TensorProduct.BaseChangeHom
public import MathlibExt.RingTheory.SimpleModule.FiniteSimpleModule

/-!
# Multiplicity one in the extension of scalars over a finite field

Let `k` be a finite field, `K` a finite extension of `k`, `A` a `k`-algebra and `V` a simple
`A`-module of finite dimension over `k`.

* `TensorProduct.BaseChange.homEquiv_mul`: the isomorphism
  `K ⊗[k] Module.End A V ≃ Module.End (K ⊗[k] A) (K ⊗[k] V)` is multiplicative;
* `IsSimpleModule.commute_end_baseChange`: the `K ⊗[k] A`-linear endomorphisms of `K ⊗[k] V`
  commute, since those of `V` form a field;
* `IsSemisimpleModule.subsingleton_of_injective_prod_of_commute`: a semisimple module whose
  endomorphisms commute contains no `W × W` with `W ≠ 0`;
* `IsSimpleModule.subsingleton_of_injective_prod_baseChange`: hence when `K ⊗[k] V` is
  semisimple, each simple module occurs in it at most once.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, the proof of Corollary 2.5.7, p. 39, and Corollaries 2.5.13 and 2.5.14 (a),
  p. 40.
-/

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct TensorProduct.BaseChange

namespace TensorProduct.BaseChange

variable (k K A : Type*) [Field k] [Field K] [Algebra k K] [Ring A]
  [Algebra k A] {V : Type*} [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]

-- The base change of a composite is the composite of the base changes.
theorem baseChangeLinearMap_mul (f g : Module.End A V) :
    baseChangeLinearMap k K A (f * g) =
      baseChangeLinearMap k K A f * baseChangeLinearMap k K A g := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul c v => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable [FiniteDimensional k K]

/-- **The extension of scalars of endomorphisms is multiplicative.** For a finite field extension
`K/k`, a `k`-algebra `A` and an `A`-module `V`, the isomorphism `homEquiv` from
`K ⊗[k] Module.End A V` onto the `K ⊗[k] A`-linear endomorphisms of `K ⊗[k] V` carries products to
composites. -/
theorem homEquiv_mul (x y : K ⊗[k] Module.End A V) :
    homEquiv k K A (x * y) = homEquiv k K A x * homEquiv k K A y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | tmul c f =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | tmul d g =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, homEquiv_tmul, homEquiv_tmul, homEquiv_tmul,
        baseChangeLinearMap_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

end TensorProduct.BaseChange

open TensorProduct TensorProduct.BaseChange

/-- **A semisimple module with commuting endomorphisms is multiplicity-free.** Let `M` be a
semisimple `R`-module any two of whose endomorphisms commute. If `W × W` embeds in `M`, then
`W = 0`: each simple module occurs in `M` at most once. -/
theorem IsSemisimpleModule.subsingleton_of_injective_prod_of_commute {R M W : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] [AddCommGroup W] [Module R W]
    (h : ∀ f g : Module.End R M, Commute f g) (φ : W × W →ₗ[R] M) (hφ : Function.Injective φ) :
    Subsingleton W := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range φ)
  let e := LinearEquiv.ofInjective φ hφ
  let π := Submodule.projectionOnto (LinearMap.range φ) C hC
  -- the swap and the first projection of `W × W`, extended by `0` on `C`
  let σ : Module.End R M :=
    (LinearMap.range φ).subtype ∘ₗ e.toLinearMap ∘ₗ (LinearEquiv.prodComm R W W).toLinearMap ∘ₗ
      e.symm.toLinearMap ∘ₗ π
  let τ : Module.End R M :=
    (LinearMap.range φ).subtype ∘ₗ e.toLinearMap ∘ₗ (LinearMap.inl R W W ∘ₗ LinearMap.fst R W W) ∘ₗ
      e.symm.toLinearMap ∘ₗ π
  have hπ : ∀ x : W × W, e.symm (π (φ x)) = x := fun x => by
    have : φ x = ((e x : LinearMap.range φ) : M) := (LinearEquiv.ofInjective_apply φ x).symm
    rw [this, Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
  have hσ : ∀ x : W × W, σ (φ x) = φ x.swap := fun x => by
    simp only [σ, LinearMap.comp_apply, hπ, LinearEquiv.coe_coe, LinearEquiv.prodComm_apply,
      Submodule.subtype_apply, LinearEquiv.ofInjective_apply, e]
  have hτ : ∀ x : W × W, τ (φ x) = φ (x.1, 0) := fun x => by
    simp only [τ, LinearMap.comp_apply, hπ, LinearEquiv.coe_coe, LinearMap.fst_apply,
      LinearMap.inl_apply, Submodule.subtype_apply, LinearEquiv.ofInjective_apply, e]
  refine ⟨fun w w' => ?_⟩
  suffices ∀ w : W, w = 0 by rw [this w, this w']
  intro w
  have hc := congrArg (fun f : Module.End R M => f (φ (w, 0))) (h σ τ).eq
  simp only [mul_apply_eq_comp, hτ, hσ, Prod.swap_prod_mk] at hc
  have : φ (0, w) = φ (0, 0) := by rw [hc]
  simpa using congrArg Prod.snd (hφ this)

/-- **The endomorphisms of the extension of scalars of a simple module over a finite field
commute.** Let `k` be a finite field, `K` a finite extension of `k`, `A` a `k`-algebra and `V` a
simple `A`-module of finite dimension over `k`. Then any two `K ⊗[k] A`-linear endomorphisms of
`K ⊗[k] V` commute: they come from `K ⊗[k] Module.End A V`, which is commutative, since
`Module.End A V` is a field.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, the proof of Corollary 2.5.7, p. 39 (with Theorem 2.2.4, p. 28). -/
theorem IsSimpleModule.commute_end_baseChange (k K : Type*) {A V : Type*} [Field k] [Finite k]
    [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module A V] [Module k V] [IsScalarTower k A V] [FiniteDimensional k V] [IsSimpleModule A V]
    (f g : Module.End (K ⊗[k] A) (K ⊗[k] V)) : Commute f g := by
  have : Finite V := Module.finite_of_finite k
  let _ : CommRing (Module.End A V) :=
    { (inferInstance : Ring (Module.End A V)) with
      mul_comm := (IsSimpleModule.isField_end (A := A) (V := V)).mul_comm }
  obtain ⟨x, rfl⟩ := (homEquiv k K A (V := V) (W := V)).surjective f
  obtain ⟨y, rfl⟩ := (homEquiv k K A (V := V) (W := V)).surjective g
  change homEquiv k K A x * homEquiv k K A y = homEquiv k K A y * homEquiv k K A x
  rw [← homEquiv_mul, ← homEquiv_mul, mul_comm]

/-- **Multiplicity one in the extension of scalars over a finite field.** Let `k` be a finite
field, `K` a finite extension of `k`, `A` a `k`-algebra and `V` a simple `A`-module of finite
dimension over `k`, and suppose that `K ⊗[k] V` is a semisimple `K ⊗[k] A`-module. If `W × W`
embeds in `K ⊗[k] V` as a `K ⊗[k] A`-module, then `W = 0`: each simple `K ⊗[k] A`-module occurs in
`K ⊗[k] V` at most once.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, the proof of Corollary 2.5.7, p. 39
(`K ⊗_k End_A(V) = End_{A_K}(V_K) = End_{A_K}(W^e) = Mat_e(End_{A_K}(W))`), and Corollaries 2.5.13
and 2.5.14 (a), p. 40. -/
theorem IsSimpleModule.subsingleton_of_injective_prod_baseChange (k K : Type*) {A V W : Type*}
    [Field k] [Finite k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] [FiniteDimensional k V]
    [IsSimpleModule A V] [IsSemisimpleModule (K ⊗[k] A) (K ⊗[k] V)] [AddCommGroup W]
    [Module (K ⊗[k] A) W] (φ : W × W →ₗ[K ⊗[k] A] K ⊗[k] V) (hφ : Function.Injective φ) :
    Subsingleton W :=
  IsSemisimpleModule.subsingleton_of_injective_prod_of_commute
    (IsSimpleModule.commute_end_baseChange k K) φ hφ
