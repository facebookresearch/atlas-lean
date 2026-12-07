/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FiniteAbelian.TorsionByPow

@[expose] public section

-- Consumer with the original binders.
example {H : Type*} [AddCommGroup H] [Finite H] {n r : ℕ} (hn : 0 < n)
    (hcard : ∀ m : ℕ, 0 < m → m ∣ n →
      Nat.card (Submodule.torsionBy ℤ H (m : ℤ)) = m ^ r) :
    Nonempty ((Fin r → ZMod n) ≃+ Submodule.torsionBy ℤ H (n : ℤ)) :=
  AddCommGroup.nonempty_pi_zmod_addEquiv_torsionBy_of_card_torsionBy_eq_pow hn hcard

-- With `r = 0`, the counts make `H[n]` trivial.
example {H : Type*} [AddCommGroup H] [Finite H] {n : ℕ} (hn : 0 < n)
    (hcard : ∀ m : ℕ, 0 < m → m ∣ n → Nat.card (Submodule.torsionBy ℤ H (m : ℤ)) = 1) :
    Nonempty ((Fin 0 → ZMod n) ≃+ Submodule.torsionBy ℤ H (n : ℤ)) :=
  AddCommGroup.nonempty_pi_zmod_addEquiv_torsionBy_of_card_torsionBy_eq_pow hn
    (fun m hm hmn => by rw [hcard m hm hmn, pow_zero])

-- A concrete instance: `ZMod 6 × ZMod 6` has `m ^ 2` elements killed by each divisor `m` of `6`.
example : Nonempty ((Fin 2 → ZMod 6) ≃+
    Submodule.torsionBy ℤ (ZMod 6 × ZMod 6) ((6 : ℕ) : ℤ)) :=
  AddCommGroup.nonempty_pi_zmod_addEquiv_torsionBy_of_card_torsionBy_eq_pow (by norm_num)
    (fun m hm hmn => by
      have hm6 : m ≤ 6 := Nat.le_of_dvd (by norm_num) hmn
      refine (Nat.card_congr (Equiv.subtypeEquivRight
        fun x => Submodule.mem_torsionBy_iff (m : ℤ) x)).trans ?_
      rw [Nat.card_eq_fintype_card]
      interval_cases m <;> first | decide | (exfalso; norm_num at hmn))

-- The counts matter: `ZMod 4` has `4 = 4 ^ 1` elements killed by `4`, but only `2 ≠ 2 ^ 2`
-- killed by `2`, and its `4`-torsion is not `(ZMod 4) ^ 2`.
example : ¬ Nonempty ((Fin 2 → ZMod 4) ≃+ Submodule.torsionBy ℤ (ZMod 4) ((4 : ℕ) : ℤ)) := by
  rintro ⟨e⟩
  have h := Nat.card_congr e.toEquiv
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h
  have hle : Nat.card (Submodule.torsionBy ℤ (ZMod 4) ((4 : ℕ) : ℤ)) ≤ Nat.card (ZMod 4) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Nat.card_zmod, ← h] at hle
  norm_num at hle
