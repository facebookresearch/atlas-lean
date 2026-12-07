/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Injectivity of the Plücker map

Let `V` be a finite-dimensional vector space over a field `K`. A `k`-dimensional subspace
`W ⊆ V` determines the line `⋀ᵏ W ⊆ ⋀ᵏ V`: the image of `⋀ᵏ W` under the map induced by the
inclusion `W ↪ V`, which is one-dimensional. This defines the Plücker map
`exteriorPower.pluckerMap` from the `k`-dimensional subspaces of `V` to the projectivization of
`⋀ᵏ V`, and we prove that it is injective (`exteriorPower.pluckerMap_injective`).

The idea of the proof: if `b` is a basis of `W`, then `W` consists of the vectors `v` with
`v ∧ b₁ ∧ ⋯ ∧ bₖ = 0` (`exteriorPower.mem_span_iff_ιMulti_cons_eq_zero`), and this condition only
depends on the Plücker line, spanned by `b₁ ∧ ⋯ ∧ bₖ`.

We prove injectivity only; the algebraic or holomorphic structure of the Grassmannian, which makes
this map an embedding, is not formalised here. Mathlib's `Module.Grassmannian` uses the dual
convention, parametrising quotients of `V` rather than subspaces.

## Main declarations

* `exteriorPower.ιMulti_ne_zero_of_linearIndependent`: the wedge of a linearly independent family
  is nonzero.
* `exteriorPower.mem_span_iff_ιMulti_cons_eq_zero`.
* `exteriorPower.finrank_range_map_subtype`: `⋀ᵏ W ⊆ ⋀ᵏ V` is a line when `dim W = k`.
* `exteriorPower.pluckerMap`, `exteriorPower.submodule_pluckerMap` and
  `exteriorPower.pluckerMap_injective`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Exercise 2.1.11.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace exteriorPower

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The wedge of a linearly independent family of vectors is nonzero. -/
theorem ιMulti_ne_zero_of_linearIndependent {n : ℕ} {v : Fin n → V}
    (hv : LinearIndependent K v) : ιMulti K n v ≠ 0 := by
  set s₀ : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  have hne : ιMulti_family K n v s₀ ≠ 0 :=
    (ιMulti_family_linearIndependent_field n hv).ne_zero s₀
  have hid : ∀ i : Fin n, (Set.powersetCard.ofFinEmbEquiv.symm s₀) i = i := by
    intro i
    have h := Finset.orderEmbOfFin_unique (s := Finset.univ) s₀.2 (f := id)
      (fun x => Finset.mem_univ x) strictMono_id
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    simpa using congrFun h.symm i
  have hval : ιMulti_family K n v s₀ = ιMulti K n v := by
    change ιMulti K n (v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s₀)) = _
    congr 1
    funext i
    simp [hid]
  rwa [hval] at hne

/-- If `b` is linearly independent, a vector `v` lies in the span of `b` if and only if
`v ∧ b₁ ∧ ⋯ ∧ bₙ = 0`. -/
theorem mem_span_iff_ιMulti_cons_eq_zero {n : ℕ} {b : Fin n → V} (hb : LinearIndependent K b)
    (v : V) :
    v ∈ Submodule.span K (Set.range b) ↔ ιMulti K (n + 1) (Fin.cons v b : Fin (n + 1) → V) = 0 := by
  constructor
  · intro hv
    refine AlternatingMap.map_linearDependent _ _ fun hli => ?_
    exact ((linearIndependent_finCons.1 hli).2) hv
  · intro h
    by_contra hv
    exact ιMulti_ne_zero_of_linearIndependent (linearIndependent_finCons.2 ⟨hb, hv⟩) h

/-- If `W` has dimension `k`, the image of `⋀ᵏ W` in `⋀ᵏ V` is a line. -/
theorem finrank_range_map_subtype {k : ℕ} {W : Submodule K V} [Module.Finite K W]
    (hW : Module.finrank K W = k) :
    Module.finrank K (LinearMap.range (map k W.subtype)) = 1 := by
  rw [LinearMap.finrank_range_of_inj (map_injective_field (Submodule.subtype_injective W)),
    finrank_eq, hW, Nat.choose_self]

/-- A basis `b` of a `k`-dimensional subspace `W ⊆ V`, viewed in `V`, whose wedge lies in the image
of `⋀ᵏ W` in `⋀ᵏ V`. -/
private theorem exists_wedge {k : ℕ} {W : Submodule K V} [Module.Finite K W]
    (hW : Module.finrank K W = k) :
    ∃ b : Fin k → V, LinearIndependent K b ∧ Submodule.span K (Set.range b) = W ∧
      ιMulti K k b ∈ LinearMap.range (map k W.subtype) := by
  let b₀ := Module.Free.chooseBasis K W
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex K W) = k := by
    rw [← Module.finrank_eq_card_basis b₀, hW]
  let bW : Module.Basis (Fin k) K W := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  refine ⟨W.subtype ∘ bW, bW.linearIndependent.map' W.subtype
    (LinearMap.ker_eq_bot.2 (Submodule.subtype_injective W)), ?_,
    ⟨ιMulti K k bW, map_apply_ιMulti _ _⟩⟩
  have h := congrArg (Submodule.map W.subtype) bW.span_eq
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h

private theorem coe_smul_ιMulti {n : ℕ} (c : K) (v : Fin n → V) :
    ((c • ιMulti K n v : ⋀[K]^n V) : ExteriorAlgebra K V) = c • ExteriorAlgebra.ιMulti K n v := by
  rw [← Submodule.coe_subtype, map_smul, Submodule.coe_subtype, ιMulti_apply_coe]

variable [FiniteDimensional K V]

/-- Two `k`-dimensional subspaces with the same image of their `k`-th exterior powers are
contained in each other. -/
private theorem le_of_range_map_subtype_eq {k : ℕ} {A B : Submodule K V}
    (hA : Module.finrank K A = k) (hB : Module.finrank K B = k)
    (h : LinearMap.range (map k A.subtype) = LinearMap.range (map k B.subtype)) : A ≤ B := by
  intro v hv
  obtain ⟨a, ha, haA, hamem⟩ := exists_wedge hA
  obtain ⟨b, hb, hbB, hbmem⟩ := exists_wedge hB
  -- the wedge of `b` is a multiple of the wedge of `a`
  obtain ⟨c, hc⟩ : ∃ c : K, c • ιMulti K k a = ιMulti K k b := by
    rw [← h] at hbmem
    rw [eq_span_singleton_of_mem_of_finrank_eq_one (finrank_range_map_subtype hA) hamem
      (ιMulti_ne_zero_of_linearIndependent ha)] at hbmem
    exact Submodule.mem_span_singleton.1 hbmem
  -- `v ∧ a = 0` since `v ∈ A`, hence `v ∧ b = 0`, hence `v ∈ B`
  have hva : ιMulti K (k + 1) (Fin.cons v a : Fin (k + 1) → V) = 0 :=
    (mem_span_iff_ιMulti_cons_eq_zero ha v).1 (haA ▸ hv)
  rw [← hbB, mem_span_iff_ιMulti_cons_eq_zero hb v]
  apply Subtype.ext
  have hc' : ExteriorAlgebra.ιMulti K k b = c • ExteriorAlgebra.ιMulti K k a := by
    have := congrArg (fun x : ⋀[K]^k V => (x : ExteriorAlgebra K V)) hc
    simp only [ιMulti_apply_coe] at this
    rw [← this, coe_smul_ιMulti]
  have e : ExteriorAlgebra.ιMulti K (k + 1) (Fin.cons v b) =
      c • ExteriorAlgebra.ιMulti K (k + 1) (Fin.cons v a) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero,
      Fin.cons_zero]
    change ExteriorAlgebra.ι K v * ExteriorAlgebra.ιMulti K k b =
      c • (ExteriorAlgebra.ι K v * ExteriorAlgebra.ιMulti K k a)
    rw [hc', mul_smul_comm]
  rw [ιMulti_apply_coe, e, ← coe_smul_ιMulti, hva, smul_zero]

variable (K V)

/-- The **Plücker map**: a `k`-dimensional subspace `W ⊆ V` is sent to the line `⋀ᵏ W ⊆ ⋀ᵏ V`,
a point of the projectivization of `⋀ᵏ V`. -/
noncomputable def pluckerMap (k : ℕ) :
    {W : Submodule K V // Module.finrank K W = k} → Projectivization K (⋀[K]^k V) :=
  fun W => Projectivization.mk'' _ (finrank_range_map_subtype W.2)

variable {K V}

/-- The Plücker line of `W` is the image of `⋀ᵏ W` in `⋀ᵏ V`. -/
theorem submodule_pluckerMap {k : ℕ} (W : {W : Submodule K V // Module.finrank K W = k}) :
    (pluckerMap K V k W).submodule = LinearMap.range (map k W.1.subtype) :=
  Projectivization.submodule_mk'' _ _

/-- **The Plücker map is injective**: a `k`-dimensional subspace of `V` is determined by its
Plücker line in `⋀ᵏ V`. -/
theorem pluckerMap_injective (k : ℕ) : Function.Injective (pluckerMap K V k) := by
  intro W W' h
  have hr := congrArg Projectivization.submodule h
  rw [submodule_pluckerMap, submodule_pluckerMap] at hr
  exact Subtype.ext (le_antisymm (le_of_range_map_subtype_eq W.2 W'.2 hr)
    (le_of_range_map_subtype_eq W'.2 W.2 hr.symm))

end exteriorPower
