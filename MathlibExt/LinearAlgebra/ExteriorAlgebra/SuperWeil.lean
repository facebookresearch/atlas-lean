/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorAlgebra.Coalgebra
public import MathlibExt.LinearAlgebra.ExteriorAlgebra.Parity
public import MathlibExt.RingTheory.SuperAlgebra.WeilAlgebra

/-!
# Exterior algebras as finite super-Weil algebras

If a module `M` over a commutative ring is spanned by a finite family `g : ι → M`, the
`(Nat.card ι + 1)`st power of the kernel of the scalar-part augmentation
`ExteriorAlgebra.algebraMapInv` is zero, since the exterior powers of `M` above degree
`Nat.card ι` vanish. The augmentation kills every generator, is invariant under the grade
involution (`ExteriorAlgebra.algebraMapInv_ι`, `ExteriorAlgebra.algebraMapInv_involute`), and
vanishes on the odd piece `CliffordAlgebra.evenOdd 0 1` in every characteristic. Over a field,
the exterior algebra of a finite-dimensional space is therefore a super-Weil algebra of order
`Module.finrank k V`, generalizing the Grassmann algebras of Balduzzi–Carmeli–Fioresi.

## References

* L. Balduzzi, C. Carmeli, R. Fioresi, *A comparison of the functors of points of
  supermanifolds*, J. Algebra Appl. 12 (2013), 1250152, Example 3.5 (arXiv:0902.1824).
-/

@[expose] public section

noncomputable section

universe u v w

namespace ExteriorAlgebra

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The scalar-part augmentation `algebraMapInv` of an exterior algebra over a commutative ring
vanishes on the odd piece `CliffordAlgebra.evenOdd 0 1` of its even/odd grading. No
cancellation or inverse of two is assumed, so this holds in characteristic two. -/
theorem algebraMapInv_eq_zero_of_mem_evenOdd_one {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1) : algebraMapInv x = 0 := by
  induction x, hx using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
      rw [show (1 : ZMod 2).val = 1 from rfl, pow_one] at hv
      obtain ⟨m, rfl⟩ := hv
      exact algebraMapInv_ι R M m
  | add x y hx hy ihx ihy => rw [map_add, ihx, ihy, add_zero]
  | ι_mul_ι_mul m₁ m₂ x hx ih =>
      change algebraMapInv (ι R m₁ * ι R m₂ * x) = 0
      rw [map_mul, map_mul, algebraMapInv_ι R M m₁, zero_mul, zero_mul]

/-- The elements of exterior degree at least `d`: the supremum of the exterior powers
`⋀[R]^(d + i) M`. -/
private def degreeAtLeast (d : ℕ) : Submodule R (ExteriorAlgebra R M) :=
  ⨆ i, ⋀[R]^(d + i) M

private theorem exteriorPower_le_degreeAtLeast {d n : ℕ} (h : d ≤ n) :
    ⋀[R]^n M ≤ degreeAtLeast (R := R) (M := M) d := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact le_iSup (fun i ↦ ⋀[R]^(d + i) M) i

private theorem degreeAtLeast_mul_le (a b : ℕ) :
    degreeAtLeast (R := R) (M := M) a * degreeAtLeast b ≤ degreeAtLeast (a + b) := by
  simp only [degreeAtLeast, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro j i
  rw [← pow_add]
  exact exteriorPower_le_degreeAtLeast (by omega)

private theorem sub_algebraMap_mem_degreeAtLeast_one (x : ExteriorAlgebra R M) :
    x - algebraMap R _ (algebraMapInv x) ∈ degreeAtLeast (R := R) (M := M) 1 := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      exact Submodule.zero_mem _
  | ι m =>
      rw [algebraMapInv_ι R M, map_zero, sub_zero]
      refine exteriorPower_le_degreeAtLeast (n := 1) le_rfl ?_
      change ι R m ∈ LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M) ^ 1
      rw [pow_one]
      exact LinearMap.mem_range_self _ m
  | mul x y hx hy =>
      have hle : degreeAtLeast (R := R) (M := M) (1 + 1) ≤ degreeAtLeast 1 := by
        simp only [degreeAtLeast, iSup_le_iff]
        intro i
        exact exteriorPower_le_degreeAtLeast (by omega)
      have hc : algebraMap R (ExteriorAlgebra R M) (algebraMapInv y) * x =
          x * algebraMap R _ (algebraMapInv y) := Algebra.commutes _ x
      have hc' : algebraMap R (ExteriorAlgebra R M) (algebraMapInv y) *
          algebraMap R _ (algebraMapInv x) =
            algebraMap R _ (algebraMapInv x) * algebraMap R _ (algebraMapInv y) :=
        Algebra.commutes _ _
      have key : x * y - algebraMap R _ (algebraMapInv (x * y)) =
          algebraMapInv x • (y - algebraMap R _ (algebraMapInv y)) +
            algebraMapInv y • (x - algebraMap R _ (algebraMapInv x)) +
              (x - algebraMap R _ (algebraMapInv x)) * (y - algebraMap R _ (algebraMapInv y)) := by
        rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
        simp only [mul_sub, sub_mul, hc, hc']
        abel
      rw [key]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy)
        (Submodule.smul_mem _ _ hx)) (hle (degreeAtLeast_mul_le 1 1 (Submodule.mul_mem_mul hx hy)))
  | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy

/-- Let `M` be a module over a commutative ring `R`, spanned by a finite family `g : ι → M`. The
`(Nat.card ι + 1)`st power of the two-sided ideal of elements of `ExteriorAlgebra R M` with zero
scalar part `algebraMapInv` is zero. -/
theorem ker_algebraMapInv_pow_eq_bot {ι : Type w} [Finite ι] (g : ι → M)
    (hg : Submodule.span R (Set.range g) = ⊤) :
    RingHom.ker (algebraMapInv : ExteriorAlgebra R M →ₐ[R] R).toRingHom ^ (Nat.card ι + 1) =
      ⊥ := by
  let K := LinearMap.ker (algebraMapInv : ExteriorAlgebra R M →ₐ[R] R).toLinearMap
  have hK : K ≤ degreeAtLeast 1 := by
    intro x hx
    have hx' : algebraMapInv x = 0 := hx
    simpa [hx'] using sub_algebraMap_mem_degreeAtLeast_one (R := R) x
  have hpow (n : ℕ) : K ^ n ≤ degreeAtLeast n := by
    induction n with
    | zero =>
        rw [pow_zero]
        exact exteriorPower_le_degreeAtLeast (n := 0) le_rfl
    | succ n ih =>
        rw [pow_succ]
        exact (Submodule.mul_le.mpr fun a ha b hb ↦ Submodule.mul_mem_mul (ih ha) (hK hb)).trans
          (degreeAtLeast_mul_le n 1)
  have htop : degreeAtLeast (R := R) (M := M) (Nat.card ι + 1) = ⊥ := by
    refine le_bot_iff.mp (iSup_le fun i ↦ ?_)
    have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g hg
      (Nat.card ι + 1 + i) (by omega)
    exact (Submodule.subsingleton_iff_eq_bot.mp this).le
  have hk : K ^ (Nat.card ι + 1) = ⊥ := le_bot_iff.mp ((hpow _).trans htop.le)
  exact AlgHom.augmentationIdeal_pow_eq_bot _ (Nat.card ι) fun x hx ↦
    (Submodule.pow_eq_bot_iff_ordered_products _ _).mp hk x fun i ↦ LinearMap.mem_ker.mpr (hx i)

variable (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The exterior algebra of a finite-dimensional vector space `V` over a field `k` as a
super-Weil algebra, with parity `CliffordAlgebra.involute` (`paritySuperCommAlgebra`),
augmentation `algebraMapInv` and order `Module.finrank k V`. For `k = ℝ` or `ℂ` and
`V = Fin q → k`, this is the Grassmann algebra of Balduzzi–Carmeli–Fioresi, *A comparison of the
functors of points of supermanifolds*, Example 3.5. -/
def superWeilAlgebra : SuperWeilAlgebra k (ExteriorAlgebra k V) where
  super := paritySuperCommAlgebra
  augmentation := algebraMapInv
  augmentation_parity := algebraMapInv_involute k V
  moduleFinite := Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
  order := Module.finrank k V
  kernel_products := by
    have h := ker_algebraMapInv_pow_eq_bot (Module.finBasis k V) (Module.finBasis k V).span_eq
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    exact AlgHom.list_ofFn_prod_eq_zero_of_pow_eq_bot _ h

end ExteriorAlgebra
