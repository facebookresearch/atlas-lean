/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Exponent

/-!
# A finite abelian `p`-group with at most `p` elements of order dividing `p` is cyclic

`isAddCyclic_of_natCard_torsionBy_prime_le`: if `G` is an additive commutative group of order `p^m`
for a prime `p`, and the `p`-torsion `G[p]` has at most `p` elements, then `G` is cyclic.

Multiplication by `p` maps `G[p^(k+1)]` to `G[p^k]` with kernel `G[p]`, so `#G[p^k] ≤ p^k` for
every `k`. The exponent of `G` is a power `p^j` of `p` dividing `p^m`, and `G = G[p^j]`, so
`p^m ≤ p^j`; hence the exponent is `#G` and `G` is cyclic (`IsAddCyclic.of_exponent_eq_card`).
-/

@[expose] public section

variable {G : Type*} [AddCommGroup G]

/-- Multiplication by `p` on the `p^(k+1)`-torsion, with image in the `p^k`-torsion and kernel the
`p`-torsion, gives `#G[p^(k+1)] ≤ #G[p^k] · #G[p]`. -/
private theorem natCard_torsionBy_pow_succ_le [Finite G] (p k : ℕ) :
    Nat.card (Submodule.torsionBy ℤ G ((p ^ (k + 1) : ℕ) : ℤ)) ≤
      Nat.card (Submodule.torsionBy ℤ G ((p ^ k : ℕ) : ℤ)) *
        Nat.card (Submodule.torsionBy ℤ G (p : ℤ)) := by
  classical
  set A := (Submodule.torsionBy ℤ G ((p ^ (k + 1) : ℕ) : ℤ)).toAddSubgroup
  set B := (Submodule.torsionBy ℤ G ((p ^ k : ℕ) : ℤ)).toAddSubgroup
  set C := (Submodule.torsionBy ℤ G (p : ℤ)).toAddSubgroup
  let f : A →+ G := (p • AddMonoidHom.id G).comp A.subtype
  have hA : Nat.card A = Nat.card f.range * Nat.card f.ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  have hrange : f.range ≤ B := by
    rintro _ ⟨x, rfl⟩
    have hx : ((p ^ (k + 1) : ℕ) : ℤ) • (x : G) = 0 := (Submodule.mem_torsionBy_iff _ _).mp x.2
    change (p • (x : G)) ∈ Submodule.torsionBy ℤ G ((p ^ k : ℕ) : ℤ)
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul, smul_smul, ← pow_succ]
    rwa [natCast_zsmul] at hx
  have hker : Nat.card f.ker = Nat.card C := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1 : G), ?_⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have hx : p • ((x.1 : A) : G) = 0 := x.2
      change ((x.1 : A) : G) ∈ Submodule.torsionBy ℤ G (p : ℤ)
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
      exact hx
    · have hy : (p : ℤ) • (y.1 : G) = 0 := (Submodule.mem_torsionBy_iff _ _).mp y.2
      change (y.1 : G) ∈ Submodule.torsionBy ℤ G ((p ^ (k + 1) : ℕ) : ℤ)
      rw [Submodule.mem_torsionBy_iff, natCast_zsmul, pow_succ', mul_nsmul]
      rw [natCast_zsmul] at hy
      rw [hy, nsmul_zero]
    · have hy : (p : ℤ) • (y.1 : G) = 0 := (Submodule.mem_torsionBy_iff _ _).mp y.2
      change p • (y.1 : G) = 0
      rwa [natCast_zsmul] at hy
  change Nat.card A ≤ Nat.card B * Nat.card C
  rw [hA, hker]
  exact Nat.mul_le_mul_right _ (AddSubgroup.card_le_of_le hrange)

/-- If `#G[p] ≤ p`, then `#G[p^k] ≤ p^k` for every `k`. -/
private theorem natCard_torsionBy_prime_pow_le [Finite G] {p : ℕ}
    (hp : Nat.card (Submodule.torsionBy ℤ G (p : ℤ)) ≤ p) (k : ℕ) :
    Nat.card (Submodule.torsionBy ℤ G ((p ^ k : ℕ) : ℤ)) ≤ p ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_one]
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => Subtype.ext ?_⟩
    have hx : (1 : ℤ) • (x : G) = 0 := (Submodule.mem_torsionBy_iff _ _).mp x.2
    have hy : (1 : ℤ) • (y : G) = 0 := (Submodule.mem_torsionBy_iff _ _).mp y.2
    rw [one_smul] at hx hy
    rw [hx, hy]
  | succ k ih =>
    calc _ ≤ _ := natCard_torsionBy_pow_succ_le p k
      _ ≤ p ^ k * p := Nat.mul_le_mul ih hp
      _ = p ^ (k + 1) := (pow_succ p k).symm

/-- **A finite abelian `p`-group with at most `p` elements of order dividing `p` is cyclic.** Let
`G` be an additive commutative group of order `p^m`, where `p` is a prime, such that the
`p`-torsion `G[p] = {x ∈ G | p • x = 0}` has at most `p` elements. Then `G` is cyclic. -/
theorem isAddCyclic_of_natCard_torsionBy_prime_le {p m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ m) (hpG : Nat.card (Submodule.torsionBy ℤ G (p : ℤ)) ≤ p) :
    IsAddCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  refine IsAddCyclic.of_exponent_eq_card ?_
  have hdvd : AddMonoid.exponent G ∣ p ^ m := by
    refine AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun g => ?_
    rw [← hG]; exact card_nsmul_eq_zero'
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have htop : Nat.card (Submodule.torsionBy ℤ G ((p ^ j : ℕ) : ℤ)) = Nat.card G := by
    rw [← he]
    refine Nat.card_congr ⟨fun x => x.1, fun x => ⟨x, ?_⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
    exact AddMonoid.exponent_nsmul_eq_zero x
  have hle := natCard_torsionBy_prime_pow_le hpG j
  rw [htop, hG] at hle
  have hmj : m ≤ j := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  rw [he, hG, le_antisymm hj hmj]
