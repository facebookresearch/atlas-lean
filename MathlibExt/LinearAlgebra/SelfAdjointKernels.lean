/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Kernels of operators that are self-adjoint for an anisotropic form

Let `B` be an anisotropic sesquilinear form on a vector space `V` over a field with an
involution (`B x x = 0` only for `x = 0`), and let `A` be an endomorphism that is
self-adjoint for `B`. Then `ker A` and `range A` are disjoint, and complementary when `V`
is finite-dimensional. Consequently, when `V` is finite-dimensional, the kernel of a
product of pairwise commuting such operators is contained in the sum of their kernels.
For self-adjoint idempotents `p` and `q`, the operator `p * (1 - q) * p` is self-adjoint
and `ker (p * (1 - q) * p) ⊓ range p` is `range p ⊓ range q`.

These are the operator-theoretic steps of a tensor-free proof of the fixed-vector lemma
in Carlton's proof of the Atkin-Lehner main lemma.

## Main statements

* `LinearMap.isCompl_ker_range_of_anisotropic_of_isAdjointPair`
* `LinearMap.ker_list_prod_le_iSup_ker_of_anisotropic_of_isAdjointPair_of_commute`
* `LinearMap.ker_mul_one_sub_mul_inf_range_eq_of_anisotropic_of_isIdempotentElem_of_isAdjointPair`

## References

* D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, proof of Theorem 1.
* M. Corato Zanarella, *Atkin-Lehner theory* (2018), Theorem 4.6.
-/

@[expose] public section

namespace LinearMap

variable {K V ι : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {B : V →ₗ[K] V →ₗ⋆[K] K}

-- For an operator that is self-adjoint for an anisotropic form, kernel and range
-- are disjoint. The operator need not be idempotent (for idempotents, Mathlib's
-- `LinearMap.IsIdempotentElem.isCompl` applies without any form).
theorem disjoint_ker_range_of_anisotropic_of_isAdjointPair (hB : ∀ x, B x x = 0 → x = 0)
    {A : Module.End K V} (hA : IsAdjointPair B B A A) : Disjoint (ker A) (range A) := by
  rw [Submodule.disjoint_def]
  rintro _ hx ⟨y, rfl⟩
  apply hB
  rw [hA y (A y), mem_ker.mp hx, map_zero]

-- In finite dimension, kernel and range of such an operator are complements.
theorem isCompl_ker_range_of_anisotropic_of_isAdjointPair [FiniteDimensional K V]
    (hB : ∀ x, B x x = 0 → x = 0) {A : Module.End K V} (hA : IsAdjointPair B B A A) :
    IsCompl (ker A) (range A) := by
  rw [Submodule.isCompl_iff_disjoint _ _
    ((finrank_range_add_finrank_ker A).symm.trans (add_comm _ _)).le]
  exact disjoint_ker_range_of_anisotropic_of_isAdjointPair hB hA

-- In finite dimension, if `A` is self-adjoint for an anisotropic form and commutes
-- with `C`, then `ker (A * C) ≤ ker A ⊔ ker C`.
theorem ker_mul_le_ker_sup_ker_of_anisotropic_of_isAdjointPair_of_commute [FiniteDimensional K V]
    (hB : ∀ x, B x x = 0 → x = 0) {A C : Module.End K V} (hA : IsAdjointPair B B A A)
    (hAC : Commute A C) : ker (A * C) ≤ ker A ⊔ ker C := by
  intro x hx
  rw [mem_ker, mul_apply_eq_comp] at hx
  have hx' : x ∈ ker A ⊔ range A := by
    rw [(isCompl_ker_range_of_anisotropic_of_isAdjointPair hB hA).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨x₀, hx₀, _, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx'
  have hcomm : ∀ z, A (C z) = C (A z) := fun z => by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hAC.eq]
  have hCx₀ : A (C x₀) = 0 := by rw [hcomm, mem_ker.mp hx₀, map_zero]
  have hker : C (A y) ∈ ker A := by
    rw [mem_ker]
    rw [map_add, map_add, hCx₀, zero_add] at hx
    exact hx
  have hrange : C (A y) ∈ range A := ⟨C y, hcomm y⟩
  have h0 : C (A y) = 0 :=
    (Submodule.disjoint_def.mp (disjoint_ker_range_of_anisotropic_of_isAdjointPair hB hA)) _
      hker hrange
  exact Submodule.add_mem_sup hx₀ (mem_ker.mpr h0)

-- In finite dimension, the kernel of a product of pairwise commuting operators, each
-- self-adjoint for an anisotropic form, is contained in the sum of their kernels.
theorem ker_list_prod_le_iSup_ker_of_anisotropic_of_isAdjointPair_of_commute
    [FiniteDimensional K V]
    (hB : ∀ x, B x x = 0 → x = 0) (l : List ι) (A : ι → Module.End K V)
    (hA : ∀ i, IsAdjointPair B B (A i) (A i)) (hc : ∀ i j, Commute (A i) (A j)) :
    ker (l.map A).prod ≤ ⨆ i ∈ l, ker (A i) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [show ker (1 : Module.End K V) = ⊥ from ker_id]
    exact bot_le
  | cons i t ih =>
    have hcomm : Commute (A i) (t.map A).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      exact hc i j
    rw [List.map_cons, List.prod_cons]
    refine (ker_mul_le_ker_sup_ker_of_anisotropic_of_isAdjointPair_of_commute hB (hA i)
      hcomm).trans (sup_le ?_ ?_)
    · exact le_iSup₂_of_le i List.mem_cons_self le_rfl
    · refine ih.trans (iSup₂_le fun j hj => ?_)
      exact le_iSup₂_of_le j (List.mem_cons_of_mem _ hj) le_rfl

-- For self-adjoint `p` and `q`, the operator `p * (1 - q) * p` is self-adjoint.
theorem isAdjointPair_mul_one_sub_mul {p q : Module.End K V} (hp : IsAdjointPair B B p p)
    (hq : IsAdjointPair B B q q) :
    IsAdjointPair B B (p * (1 - q) * p) (p * (1 - q) * p) := by
  intro x y
  have h1q : ∀ z, (1 - q) z = z - q z := fun z => rfl
  simp only [mul_apply_eq_comp]
  rw [hp ((1 - q) (p x)) y, ← hp x ((1 - q) (p y)), h1q, h1q, map_sub B, LinearMap.sub_apply,
    map_sub (B (p x)), hq (p x) (p y)]

-- For self-adjoint idempotents `p` and `q` and an anisotropic form,
-- `ker (p * (1 - q) * p) ⊓ range p = range p ⊓ range q`.
theorem ker_mul_one_sub_mul_inf_range_eq_of_anisotropic_of_isIdempotentElem_of_isAdjointPair
    (hB : ∀ x, B x x = 0 → x = 0)
    {p q : Module.End K V} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpB : IsAdjointPair B B p p) (hqB : IsAdjointPair B B q q) :
    ker (p * (1 - q) * p) ⊓ range p = range p ⊓ range q := by
  have hfix : ∀ {r : Module.End K V}, IsIdempotentElem r → ∀ {x}, x ∈ range r → r x = x := by
    rintro r hr _ ⟨y, rfl⟩
    rw [← mul_apply_eq_comp, hr.eq]
  have h1q : ∀ z, (1 - q) z = z - q z := fun z => rfl
  apply le_antisymm
  · rintro x ⟨hxk, hxp⟩
    refine ⟨hxp, ?_⟩
    have hpx : p x = x := hfix hp hxp
    have hxk' : p ((1 - q) (p x)) = 0 := hxk
    rw [hpx, h1q] at hxk'
    have hz : x - q x = 0 := by
      apply hB
      have hqz : q (x - q x) = 0 := by
        rw [map_sub, ← mul_apply_eq_comp q q, hq.eq, sub_self]
      have h1 : B (q x) (x - q x) = 0 := by rw [hqB x (x - q x), hqz, map_zero]
      have h2 : B x (x - q x) = 0 := by
        rw [← hpx, hpB x (p x - q (p x)), hpx, hxk', map_zero]
      rw [map_sub B x (q x), LinearMap.sub_apply, h1, h2, sub_zero]
    exact ⟨x, (sub_eq_zero.mp hz).symm⟩
  · rintro x ⟨hxp, hxq⟩
    refine ⟨?_, hxp⟩
    change p ((1 - q) (p x)) = 0
    rw [hfix hp hxp, h1q, hfix hq hxq, sub_self, map_zero]

end LinearMap
