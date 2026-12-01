/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear independence of the characters of simple modules

For an algebraically closed field `K`, a `K`-algebra `A` and finitely many pairwise
non-isomorphic simple `A`-modules `S i` of finite dimension over `K`, the characters
`a ↦ Tr(a | S i)` are linearly independent over `K`
(`Module.End.linearIndependent_trace_of_isSimpleModule`). By Jacobson's density theorem and
Schur's lemma, some `a ∈ A` acts with trace `1` on one of the `S i` and `0` on the others
(`Module.End.exists_trace_eq_single_of_isSimpleModule`).

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Theorem 2.4.4 and its proof, p. 35.
-/

@[expose] public section

set_option autoImplicit false

namespace Module.End

variable (K : Type*) {A : Type*} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
  {ι : Type*} [Finite ι] (S : ι → Type*) [∀ i, AddCommGroup (S i)]
  [∀ i, Module A (S i)] [∀ i, Module K (S i)] [∀ i, IsScalarTower K A (S i)]
  [∀ i, FiniteDimensional K (S i)] [∀ i, IsSimpleModule A (S i)]

omit [Finite ι] in
/- An `A`-linear map between two non-isomorphic simple modules is zero. -/
private theorem eq_zero_of_not_iso
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) {i j : ι} (hij : i ≠ j)
    (g : S i →ₗ[A] S j) : g = 0 :=
  (LinearMap.bijective_or_eq_zero g).resolve_left fun hb =>
    hij (hS i j ⟨LinearEquiv.ofBijective g hb⟩)

omit [Finite ι] in
/- Every `A`-endomorphism of `S i` is a scalar. -/
private theorem exists_eq_smul (i : ι) (g : S i →ₗ[A] S i) : ∃ c : K, ∀ x, g x = c • x := by
  obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K (V := S i)).2 g
  exact ⟨c, fun x => by rw [← hc]; rfl⟩

/- An `A`-endomorphism `g` of `∀ i, S i` acts on the `i₀`-th component as a scalar `c` and maps
`S i₀` into itself. -/
private theorem endo_spec [DecidableEq ι] (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) (i₀ : ι)
    (g : Module.End A (∀ i, S i)) :
    ∃ c : K, (∀ m : ∀ i, S i, g m i₀ = c • m i₀) ∧
      ∀ y : S i₀, g (Pi.single i₀ y) = Pi.single i₀ (c • y) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := exists_eq_smul K S i₀ (LinearMap.proj i₀ ∘ₗ g ∘ₗ LinearMap.single A S i₀)
  have hz : ∀ i j, i ≠ j → ∀ y, (LinearMap.proj i ∘ₗ g ∘ₗ LinearMap.single A S j) y = 0 :=
    fun i j hij y => by
      rw [eq_zero_of_not_iso S hS (Ne.symm hij) (LinearMap.proj i ∘ₗ g ∘ₗ LinearMap.single A S j)]
      rfl
  refine ⟨c, fun m => ?_, fun y => ?_⟩
  · conv_lhs => rw [← Finset.univ_sum_single m, map_sum]
    rw [Finset.sum_apply, Finset.sum_eq_single i₀]
    · exact hc (m i₀)
    · intro j _ hj
      exact hz i₀ j (Ne.symm hj) (m j)
    · simp
  · funext i
    by_cases h : i = i₀
    · subst h
      simpa using hc y
    · rw [Pi.single_eq_of_ne h]
      exact hz i i₀ h y

/-- **Some element acts with trace `1` on one simple module and `0` on the others.** Let `K` be an
algebraically closed field, `A` a `K`-algebra and `S i`, `i ∈ ι`, finitely many pairwise
non-isomorphic simple `A`-modules of finite dimension over `K`. Then for every `i₀` there is
`a ∈ A` whose trace on `S i₀` is `1` and whose trace on every other `S i` is `0`. -/
theorem exists_trace_eq_single_of_isSimpleModule [DecidableEq ι]
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) (i₀ : ι) :
    ∃ a : A, ∀ i, LinearMap.trace K (S i) (DistribSMul.toLinearMap K (S i) a) =
      if i = i₀ then 1 else 0 := by
  -- a rank-one map on `S i₀` of trace `1`
  have : Nontrivial (S i₀) := IsSimpleModule.nontrivial A (S i₀)
  obtain ⟨v, hv⟩ := exists_ne (0 : S i₀)
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : Module.Dual K (S i₀), φ₀ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff K v).1 h)
  let φ : Module.Dual K (S i₀) := (φ₀ v)⁻¹ • φ₀
  have hφ : φ v = 1 := by simp [φ, hφ₀]
  -- the map `m ↦ φ (m i₀) • v` on `S i₀`, zero on the other components
  let F : (∀ i, S i) →+ (∀ i, S i) :=
    { toFun := fun m => Pi.single i₀ (φ (m i₀) • v)
      map_zero' := by simp
      map_add' := fun m m' => by simp [add_smul, Pi.single_add] }
  have hF : ∀ g : Module.End A (∀ i, S i), ∀ m, F (g m) = g (F m) := by
    intro g m
    obtain ⟨c, hc₁, hc₂⟩ := endo_spec K S hS i₀ g
    simp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hc₂, hc₁, map_smul, smul_smul, smul_eq_mul]
  let f : Module.End (Module.End A (∀ i, S i)) (∀ i, S i) :=
    { toFun := F
      map_add' := F.map_add
      map_smul' := fun g m => hF g m }
  -- density gives `a ∈ A` acting as `f` on a finite spanning set, hence everywhere
  classical
  let b := Module.finBasis K (∀ i, S i)
  obtain ⟨a, ha⟩ := jacobson_density f (Finset.univ.image b)
  have hall : ∀ m, a • m = F m := by
    let g₁ : (∀ i, S i) →ₗ[K] (∀ i, S i) := DistribSMul.toLinearMap K (∀ i, S i) a
    let g₂ : (∀ i, S i) →ₗ[K] (∀ i, S i) :=
      { toFun := F
        map_add' := F.map_add
        map_smul' := fun c m => by
          have := hF (algebraMap K (Module.End A (∀ i, S i)) c) m
          simpa [Algebra.algebraMap_eq_smul_one] using this }
    have : g₁ = g₂ := b.ext fun k => by
      have := ha (b k) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      exact this.symm
    intro m
    exact congrArg (fun g : (∀ i, S i) →ₗ[K] (∀ i, S i) => g m) this
  refine ⟨a, fun i => ?_⟩
  have hact : ∀ x : S i, a • x = if h : i = i₀ then h ▸ (φ (h ▸ x) • v) else 0 := by
    intro x
    have := congrFun (hall (Pi.single i x)) i
    rw [Pi.smul_apply, Pi.single_eq_same] at this
    rw [this]
    by_cases h : i = i₀
    · subst h
      simp [F]
    · simp [F, h]
  by_cases h : i = i₀
  · subst h
    simp only [↓reduceIte]
    have : DistribSMul.toLinearMap K (S i) a = φ.smulRight v := by
      ext x
      simpa using hact x
    rw [this, LinearMap.trace_smulRight, hφ]
  · simp only [h, ↓reduceIte]
    have : DistribSMul.toLinearMap K (S i) a = 0 := by
      ext x
      simpa [h] using hact x
    rw [this, map_zero]

/-- **The characters of non-isomorphic simple modules are linearly independent.** Let `K` be an
algebraically closed field, `A` a `K`-algebra and `S i`, `i ∈ ι`, finitely many pairwise
non-isomorphic simple `A`-modules of finite dimension over `K`. Then their characters
`a ↦ Tr(a | S i)`, as functions `A → K`, are linearly independent over `K`.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.4.4 and its proof, p. 35, in the case of a splitting
field. -/
theorem linearIndependent_trace_of_isSimpleModule
    (hS : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → i = j) :
    LinearIndependent K
      (fun i (a : A) => LinearMap.trace K (S i) (DistribSMul.toLinearMap K (S i) a)) := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨a, ha⟩ := exists_trace_eq_single_of_isSimpleModule K S hS i₀
  have := congrFun hc a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ha, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at this
  exact this

end Module.End
