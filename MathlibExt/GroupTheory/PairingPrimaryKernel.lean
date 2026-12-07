/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Torsion

import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

/-!
# Left kernels of pairings on torsion groups, one prime at a time

For a biadditive pairing `P : M →+ N →+ T` with `M` a torsion group, if for every prime `p`
the `p`-primary elements of `M` that pair to zero with the `p`-primary elements of `N` are
divisible by every power of `p` among the `p`-primary elements, then every element of `M`
that pairs to zero with all of `N` is divisible by every positive integer
(`AddMonoidHom.divisible_of_leftKernel_of_primary`).

For the Cassels–Tate pairing `Ш(K, A) × Ш(K, A^∨) → ℚ/ℤ`, the nondegeneracy theorem
stated one primary component at a time (J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, Theorem 6.13(a) (p. 82); printed page numbers) motivates the hypothesis `hp`.
The theorem proves only that each element `a` of the left kernel has, for every positive
integer `n`, some `y` in the ambient group `M` with `n • y = a`, chosen separately for each
`n`; it does not prove that `a` lies in a divisible subgroup of `M`, such as the maximal
divisible subgroup.
-/

@[expose] public section

namespace AddMonoidHom

variable {M N T : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]

/-- An element killed by `r` is divisible by any `n` prime to `r`. -/
private theorem exists_nsmul_eq_of_coprime {y : M} {r n : ℕ} (hr : r • y = 0)
    (hn : Nat.Coprime n r) : ∃ z : M, n • z = y := by
  obtain ⟨m, hm⟩ := exists_nsmul_eq_self_of_coprime
    (Nat.Coprime.coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero hr) hn)
  exact ⟨m • y, by rw [smul_comm]; exact hm⟩

/-- An element divisible by every power of `p` among the `p`-primary elements is divisible
by every positive integer. -/
private theorem exists_nsmul_eq_of_primary {p : ℕ} (hp : p.Prime) {a : M}
    (hdiv : ∀ k : ℕ, ∃ y : M, (∃ j : ℕ, p ^ j • y = 0) ∧ p ^ k • y = a)
    {n : ℕ} (hn : n ≠ 0) : ∃ y : M, n • y = a := by
  obtain ⟨k, n', hpn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  obtain ⟨y, ⟨j, hj⟩, hy⟩ := hdiv k
  have hcop : Nat.Coprime n' p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn')
  obtain ⟨z, hz⟩ := exists_nsmul_eq_of_coprime hj (Nat.Coprime.pow_right j hcop)
  exact ⟨z, by rw [mul_smul, hz, hy]⟩

/-- Let `P : M →+ N →+ T` be a biadditive pairing of abelian groups with `M` torsion. Suppose
that for every prime `p`, every `p`-primary `a : M` (one with `p ^ k • a = 0` for some `k`)
with `P a a' = 0` for every `p`-primary `a' : N` is divisible by every power of `p` among the
`p`-primary elements: for every `n` there is a `p`-primary `y : M` with `p ^ n • y = a`. Then
every `a : M` with `P a a' = 0` for all `a' : N` is divisible: for every `n > 0` there is
`y : M` with `n • y = a`.

With `T = ℚ/ℤ` and the Cassels–Tate pairing `Ш(K, A) × Ш(K, A^∨) → ℚ/ℤ`, the nondegeneracy
theorem one primary component at a time motivates `hp`. The conclusion gives each element `a`
of the left kernel, for every positive `n`, some `y` in the ambient group `M` with
`n • y = a`, chosen separately for each `n`; it does not prove that `a` lies in a divisible
subgroup of `M`, such as the maximal divisible subgroup of `Ш(K, A)`. -/
theorem divisible_of_leftKernel_of_primary (P : M →+ N →+ T) (hM : IsAddTorsion M)
    (hp : ∀ p : ℕ, p.Prime → ∀ a : M, (∃ k : ℕ, p ^ k • a = 0) →
      (∀ a' : N, (∃ k : ℕ, p ^ k • a' = 0) → P a a' = 0) →
      ∀ n : ℕ, ∃ y : M, (∃ k : ℕ, p ^ k • y = 0) ∧ p ^ n • y = a) :
    ∀ a : M, (∀ a' : N, P a a' = 0) → ∀ n : ℕ, 0 < n → ∃ y : M, n • y = a := by
  intro a ha n hn
  obtain ⟨m, hm0, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hM a)
  -- Strong induction on a number `m` killing `a`: split off the part of `a` primary at the
  -- least prime factor `p` of `m`, which the hypothesis handles, and recurse on the rest.
  induction m using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      rw [one_nsmul] at hma
      exact ⟨0, by rw [smul_zero, hma]⟩
    set p := m.minFac
    have hpp : p.Prime := Nat.minFac_prime hm1
    obtain ⟨e, m', hpm', hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0.ne' p hpp.ne_one
    have he : e ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at hm
      exact hpm' (hm ▸ Nat.minFac_dvd m)
    have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    have hlt : m' < m := by
      rw [hm]
      exact lt_mul_of_one_lt_left hm'0 (Nat.one_lt_pow he hpp.one_lt)
    have hcop : Nat.Coprime (p ^ e) m' :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpm')
    have hbez : ((p ^ e : ℕ) : ℤ) * Nat.gcdA (p ^ e) m' +
        (m' : ℤ) * Nat.gcdB (p ^ e) m' = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
    have hmz : ((m : ℕ) : ℤ) • a = 0 := by rw [natCast_zsmul, hma]
    set a₁ := ((m' : ℤ) * Nat.gcdB (p ^ e) m') • a with ha₁
    set a₂ := (((p ^ e : ℕ) : ℤ) * Nat.gcdA (p ^ e) m') • a with ha₂
    have hsplit : a = a₂ + a₁ := by
      rw [ha₁, ha₂, ← add_smul, hbez, one_smul]
    have hk : ∀ z : ℤ, ∀ a' : N, P (z • a) a' = 0 := by
      intro z a'
      rw [map_zsmul, AddMonoidHom.zsmul_apply, ha a', smul_zero]
    have h₁ : p ^ e • a₁ = 0 := by
      rw [ha₁, ← natCast_zsmul, smul_smul]
      rw [show ((p ^ e : ℕ) : ℤ) * ((m' : ℤ) * Nat.gcdB (p ^ e) m') =
        Nat.gcdB (p ^ e) m' * ((m : ℕ) : ℤ) by rw [hm]; push_cast; ring]
      rw [← smul_smul, hmz, smul_zero]
    have h₂ : m' • a₂ = 0 := by
      rw [ha₂, ← natCast_zsmul, smul_smul]
      rw [show (m' : ℤ) * (((p ^ e : ℕ) : ℤ) * Nat.gcdA (p ^ e) m') =
        Nat.gcdA (p ^ e) m' * ((m : ℕ) : ℤ) by rw [hm]; push_cast; ring]
      rw [← smul_smul, hmz, smul_zero]
    obtain ⟨y₁, hy₁⟩ := exists_nsmul_eq_of_primary hpp
      (hp p hpp a₁ ⟨e, h₁⟩ fun a' _ => hk _ a') hn.ne'
    obtain ⟨y₂, hy₂⟩ := ih m' hlt a₂ (hk _) hm'0 h₂
    exact ⟨y₂ + y₁, by rw [smul_add, hy₁, hy₂, ← hsplit]⟩

end AddMonoidHom
