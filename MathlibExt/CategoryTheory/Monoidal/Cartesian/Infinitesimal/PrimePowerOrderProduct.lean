/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderIdeal

/-!
# Products and sharp scalar orders in a prime-power residue ring

The product of two native order-disk coordinates ranges over the principal ideal at
the sum of their thresholds. This is a statement about the actual range: one factor
can be the generator at its threshold. Factoring the product through a third disk
is possible exactly when its threshold is at most the summed threshold, capped
at the modulus exponent.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimals

/-- The carrier product of two scalar disks maps to the ambient ring by the tensor of the
native coordinate inclusions followed by the given ring object's multiplication. -/
def orderDiskProduct (R : Type) [RingObj (C := Type) R] (k l : ℕ) :
    (higherInfinitesimals R k ⊗ higherInfinitesimals R l) ⟶ R :=
  (higherInfinitesimals.ι R k ⊗ₘ higherInfinitesimals.ι R l) ≫ μ[R]

private theorem power_at {R T : Type} [Ring R] [RingObj (C := Type) R]
    (hm : ∀ a b : R, μ[R] (a, b) = a * b) (f : T ⟶ R) (d : ℕ) (x : T) :
    (f ^ (d + 1)) x = (f x) ^ (d + 1) := by
  induction d with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ d ih =>
    rw [pow_succ, Hom.mul_def]
    change μ[R] ((f ^ (d + 1)) x, f x) = _
    exact (hm _ _).trans ((congrArg (· * f x) ih).trans (pow_succ (f x) (d + 1)).symm)

variable {p n : ℕ} [RingObj (C := Type) (ZMod (p ^ n))]
local notation "R[" p "," n "]" => ZMod (p ^ n)
local notation "D[" p "," n "," k "]" => higherInfinitesimals R[p,n] k
local notation "τ[" n "," k "]" => n ⌈/⌉ (k + 1)
local notation "coord" => higherInfinitesimals.ι

variable (hm : ∀ a b : R[p,n], μ[R[p,n]] (a, b) = a * b)
variable (hz : ∀ a : R[p,n], (0 : R[p,n] ⟶ R[p,n]) a = 0)
variable (hp : p.Prime) (hn : 0 < n)

include hm in
private theorem product_at (k l : ℕ) (x : D[p,n,k] ⊗ D[p,n,l]) :
    orderDiskProduct R[p,n] k l x = coord R[p,n] k x.1 * coord R[p,n] l x.2 :=
  hm _ _

include hm hz hp hn in
/-- The range of the actual carrier multiplication is the whole ordinary principal ideal
at the sum of the thresholds, not just a set generating that ideal. -/
theorem range_orderDiskProduct_primePower (k l : ℕ) :
    Set.range (orderDiskProduct R[p,n] k l) =
      (Ideal.span { (p : R[p,n]) ^ (τ[n,k] + τ[n,l]) } : Set R[p,n]) := by
  let g (j : ℕ) : R[p,n] := (p : R[p,n]) ^ τ[n,j]
  let e (j : ℕ) := primePowerOrderIdealEquiv hm hz hp hn j
  ext a
  change a ∈ Set.range (orderDiskProduct R[p,n] k l) ↔
    a ∈ Ideal.span { (p : R[p,n]) ^ (τ[n,k] + τ[n,l]) }
  have he : (p : R[p,n]) ^ (τ[n,k] + τ[n,l]) = g k * g l := pow_add _ _ _
  rw [he, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    have dx : g k ∣ coord R[p,n] k x := Ideal.mem_span_singleton.mp (e k x).property
    have dy : g l ∣ coord R[p,n] l y := Ideal.mem_span_singleton.mp (e l y).property
    rw [← hxy, product_at hm]
    exact mul_dvd_mul dx dy
  · rintro ⟨b, rfl⟩
    let x : primePowerOrderIdeal p n k := ⟨g k, Ideal.mem_span_singleton_self _⟩
    let y : primePowerOrderIdeal p n l := ⟨g l * b, Ideal.mem_span_singleton.mpr ⟨b, rfl⟩⟩
    refine ⟨((e k).symm x, (e l).symm y), ?_⟩
    rw [product_at hm, primePowerOrderIdealEquiv_symm_ι, primePowerOrderIdealEquiv_symm_ι]
    exact (mul_assoc (g k) (g l) b).symm

omit [RingObj (C := Type) R[p,n]] in
private theorem uniformizer_pow_zero (hp : p.Prime) (v : ℕ) :
    (p : R[p,n]) ^ v = 0 ↔ n ≤ v := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]

include hm hz hp hn in
/-- The product range is the zero ideal exactly when the summed threshold reaches the
modulus exponent. -/
theorem range_orderDiskProduct_eq_zero_iff (k l : ℕ) :
    Set.range (orderDiskProduct R[p,n] k l) = {0} ↔ n ≤ τ[n,k] + τ[n,l] := by
  rw [range_orderDiskProduct_primePower hm hz hp hn]
  constructor
  · intro h
    have hg := Ideal.mem_span_singleton_self ((p : R[p,n]) ^ (τ[n,k] + τ[n,l]))
    change (p : R[p,n]) ^ (τ[n,k] + τ[n,l]) ∈
      (Ideal.span { (p : R[p,n]) ^ (τ[n,k] + τ[n,l]) } : Set R[p,n]) at hg
    rw [h, Set.mem_singleton_iff] at hg
    exact (uniformizer_pow_zero hp _).mp hg
  · intro h
    rw [(uniformizer_pow_zero hp _).mpr h]
    ext a
    simp

omit [RingObj (C := Type) R[p,n]] in
private theorem generator_mem_order (hp : p.Prime) (hn : 0 < n) (v j : ℕ) :
    (p : R[p,n]) ^ v ∈ primePowerOrderIdeal p n j ↔ τ[n,j] ≤ v := by
  rw [primePowerOrderIdeal, Ideal.mem_span_singleton,
    ← zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos j), ← pow_mul,
    uniformizer_pow_zero hp, mul_comm v, ← ceilDiv_le_iff_le_mul (Nat.succ_pos j)]

include hm hz hp hn in
/-- The literal carrier multiplication factors through the chosen target disk precisely when
its threshold is at most the summed threshold, saturated at the modulus exponent. -/
theorem orderDiskProduct_factors_iff_primePower (k l j : ℕ) :
    (∃ f : (D[p,n,k] ⊗ D[p,n,l]) ⟶ D[p,n,j],
      f ≫ coord R[p,n] j = orderDiskProduct R[p,n] k l) ↔
      τ[n,j] ≤ min n (τ[n,k] + τ[n,l]) := by
  let g : R[p,n] := (p : R[p,n]) ^ (τ[n,k] + τ[n,l])
  have ht : τ[n,j] ≤ n := (ceilDiv_le_iff_le_mul (Nat.succ_pos j)).mpr
    (by simpa using Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le j)))
  rw [le_min_iff, and_iff_right ht]
  constructor
  · rintro ⟨f, hf⟩
    have hg : g ∈ Set.range (orderDiskProduct R[p,n] k l) := by
      rw [range_orderDiskProduct_primePower hm hz hp hn]
      exact Ideal.mem_span_singleton_self g
    obtain ⟨x, hx⟩ := hg
    have he := ConcreteCategory.congr_hom hf x
    change coord R[p,n] j (f x) = orderDiskProduct R[p,n] k l x at he
    have ha := (primePowerOrderIdealEquiv hm hz hp hn j (f x)).property
    change coord R[p,n] j (f x) ∈ primePowerOrderIdeal p n j at ha
    rw [he, hx] at ha
    exact (generator_mem_order hp hn _ j).mp ha
  · intro hv
    have hi : Ideal.span ({g} : Set R[p,n]) ≤ primePowerOrderIdeal p n j :=
      (Ideal.span_singleton_le_iff_mem (primePowerOrderIdeal p n j)).mpr
        ((generator_mem_order hp hn _ j).mpr hv)
    let f := orderDiskProduct R[p,n] k l
    have hpow : f ^ (j + 1) = 0 := ConcreteCategory.ext_apply fun x ↦ by
      have hx : f x ∈ Ideal.span ({g} : Set R[p,n]) := by
        change f x ∈ (Ideal.span ({g} : Set R[p,n]) : Set R[p,n])
        rw [← range_orderDiskProduct_primePower hm hz hp hn]
        exact ⟨x, rfl⟩
      have hx' := Ideal.mem_span_singleton.mp (hi hx)
      have hzero : (0 : (D[p,n,k] ⊗ D[p,n,l]) ⟶ R[p,n]) x = 0 :=
        (ConcreteCategory.congr_hom (AddMonObj.comp_zero f) x).symm.trans (hz (f x))
      rw [power_at hm, hzero]
      exact (zmod_primePow_pow_eq_zero_iff_dvd hp hn (Nat.succ_pos j) _).mpr hx'
    exact ⟨lift R[p,n] j f hpow, lift_ι R[p,n] j f hpow⟩

end CategoryTheory.higherInfinitesimals
