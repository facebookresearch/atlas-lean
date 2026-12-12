/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! # Unit groups of order 144 among integer residue rings -/

namespace MetaMathlibExt
namespace Totient144
open Finset
private abbrev J :=
  Fin 4

private def primes : Finset ℕ :=
  { 2, 3, 5, 7, 13, 17, 19, 37, 73 }

private def moduli : List ℕ :=
  [185, 370, 219, 292, 438, 273, 315, 364, 468, 546, 630, 285, 296, 304, 380, 432, 444, 540,
    570, 456, 504]

private def fromSet (s : Finset ℕ) : ℕ :=
  (144 * ∏ p ∈ s, p) / (∏ p ∈ s, (p - 1))

private lemma exhaustive {m : ℕ} (H : m.totient = 144) : m ∈ moduli := by
  have hs : m.primeFactors ⊆ primes := by
    intro p h; obtain ⟨P, D, _⟩ := Nat.mem_primeFactors.mp h;
    have T := Nat.totient_dvd_of_dvd D; rw [Nat.totient_prime P, H] at T
    have B := Nat.le_of_dvd (by decide : 0 < 144) T;
    exact
      (by decide +kernel : ∀ i : Fin 146, i.val.Prime → i.val - 1 ∣ 144 → i.val ∈ primes)
        ⟨p, by omega⟩ P T
  have E : fromSet m.primeFactors = m := by
    have T := Nat.totient_mul_prod_primeFactors m; rw [H] at T;
    apply Nat.div_eq_of_eq_mul_left _ T
    apply Finset.prod_pos; intro p hp;
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have T :
    ∀ s ∈ primes.powerset,
      (fromSet s).primeFactors = s →
        144 * (∏ p ∈ s, p) = fromSet s * (∏ p ∈ s, (p - 1)) → fromSet s ∈ moduli :=
    by decide +kernel
  rw [← E]; apply T _ (Finset.mem_powerset.mpr hs)
  · rw [E]
  · rw [E, ← H]; exact Nat.totient_mul_prod_primeFactors _

private abbrev G (d : J → ℕ) :=
  (i : J) → Multiplicative (ZMod (d i))

private lemma iso (m : ℕ) [NeZero m] (d g : J → ℕ) (D : ∀ i, 0 < d i)
    (U : ∀ i, (g i).Coprime m) (P : ∀ i, (g i : ZMod m) ^ (d i) = 1)
    (Z :
      ∀ a : (i : J) → Fin (d i),
        (∏ i : J, (g i : ZMod m) ^ (a i).val) = 1 → ∀ i, (a i).val = 0)
    (N : m.totient = ∏ i : J, d i) : Nonempty (G d ≃* (ZMod m)ˣ) := by
  classical
  let nz (i : J) : NeZero (d i) := ⟨(D i).ne'⟩;
  let u (i : J) := (ZMod.unitOfCoprime (g i) (U i))
  have powu (i : J) : (u i) ^ (d i) = 1 := Units.ext (by simpa [u] using P i)
  let h : G d →* (ZMod m)ˣ :=
    { toFun := fun a ↦ ∏ i, u i ^ (Multiplicative.toAdd (a i)).val
      map_one' := by simp
      map_mul' := by
        intro a b; rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl;
        intro i _;
        change u i ^ ((Multiplicative.toAdd (a i) + Multiplicative.toAdd (b i)).val) = _;
        rw [ZMod.val_add, ← pow_add]; exact (pow_eq_pow_mod _ (powu i)).symm }
  have inj : Function.Injective h := by
    apply (MonoidHom.ker_eq_bot_iff h).mp; apply le_antisymm _ bot_le; intro a ha;
    change h a = 1 at ha; change a = 1
    let c (i : J) : Fin (d i) := ⟨(Multiplicative.toAdd (a i)).val, ZMod.val_lt _⟩
    have E := congrArg Units.val ha; change Units.val (∏ i, u i ^ (c i).val) = 1 at E;
    rw [Units.coe_prod] at E;
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, u] at E
    funext i; apply Multiplicative.toAdd.injective; apply ZMod.val_injective (d i);
    change _ = (0 : ZMod (d i)).val; rw [ZMod.val_zero]; exact Z c E i
  have card : Fintype.card (G d) = Fintype.card (ZMod m)ˣ := by
    rw [ZMod.card_units_eq_totient, N, Fintype.card_pi]; apply Finset.prod_congr rfl;
    intro i _; exact (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card _)
  exact
    ⟨MulEquiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨inj, card⟩)⟩

private def mods : Fin 6 → List ℕ :=
  ![[185, 370], [219, 292, 438], [273, 315, 364, 468, 546, 630],
    [285, 296, 304, 380, 432, 444, 540, 570], [456], [504]]

private def dims : Fin 6 → J → ℕ :=
  ![![1, 1, 4, 36], ![1, 1, 2, 72], ![1, 2, 6, 12], ![1, 2, 2, 36], ![2, 2, 2, 18],
    ![2, 2, 6, 6]]

private lemma units_185 : Nonempty (G (![1, 1, 4, 36]) ≃* (ZMod 185)ˣ) := by
  apply iso 185 _ (![1, 1, 6, 2]) <;> decide +kernel

private lemma units_370 : Nonempty (G (![1, 1, 4, 36]) ≃* (ZMod 370)ˣ) := by
  apply iso 370 _ (![1, 1, 31, 3]) <;> decide +kernel

private lemma units_219 : Nonempty (G (![1, 1, 2, 72]) ≃* (ZMod 219)ˣ) := by
  apply iso 219 _ (![1, 1, 74, 5]) <;> decide +kernel

private lemma units_292 : Nonempty (G (![1, 1, 2, 72]) ≃* (ZMod 292)ˣ) := by
  apply iso 292 _ (![1, 1, 147, 5]) <;> decide +kernel

private lemma units_438 : Nonempty (G (![1, 1, 2, 72]) ≃* (ZMod 438)ˣ) := by
  apply iso 438 _ (![1, 1, 293, 5]) <;> decide +kernel

private lemma units_273 : Nonempty (G (![1, 2, 6, 12]) ≃* (ZMod 273)ˣ) := by
  apply iso 273 _ (![1, 92, 10, 2]) <;> decide +kernel

private lemma units_315 : Nonempty (G (![1, 2, 6, 12]) ≃* (ZMod 315)ˣ) := by
  apply iso 315 _ (![1, 71, 19, 2]) <;> decide +kernel

private lemma units_364 : Nonempty (G (![1, 2, 6, 12]) ≃* (ZMod 364)ˣ) := by
  apply iso 364 _ (![1, 27, 17, 5]) <;> decide +kernel

private lemma units_468 : Nonempty (G (![1, 2, 6, 12]) ≃* (ZMod 468)ˣ) := by
  apply iso 468 _ (![1, 53, 23, 5]) <;> decide +kernel

private lemma units_546 : Nonempty (G (![1, 2, 6, 12]) ≃* (ZMod 546)ˣ) := by
  apply iso 546 _ (![1, 155, 17, 5]) <;> decide +kernel

private lemma units_630 : Nonempty (G (![1, 2, 6, 12]) ≃* (ZMod 630)ˣ) := by
  apply iso 630 _ (![1, 71, 19, 13]) <;> decide +kernel

private lemma units_285 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 285)ˣ) := by
  apply iso 285 _ (![1, 56, 94, 2]) <;> decide +kernel

private lemma units_296 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 296)ˣ) := by
  apply iso 296 _ (![1, 75, 149, 5]) <;> decide +kernel

private lemma units_304 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 304)ˣ) := by
  apply iso 304 _ (![1, 39, 113, 3]) <;> decide +kernel

private lemma units_380 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 380)ˣ) := by
  apply iso 380 _ (![1, 39, 151, 3]) <;> decide +kernel

private lemma units_432 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 432)ˣ) := by
  apply iso 432 _ (![1, 55, 161, 5]) <;> decide +kernel

private lemma units_444 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 444)ˣ) := by
  apply iso 444 _ (![1, 149, 223, 5]) <;> decide +kernel

private lemma units_540 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 540)ˣ) := by
  apply iso 540 _ (![1, 161, 271, 7]) <;> decide +kernel

private lemma units_570 : Nonempty (G (![1, 2, 2, 36]) ≃* (ZMod 570)ˣ) := by
  apply iso 570 _ (![1, 151, 191, 13]) <;> decide +kernel

private lemma units_456 : Nonempty (G (![2, 2, 2, 18]) ≃* (ZMod 456)ˣ) := by
  apply iso 456 _ (![37, 77, 115, 17]) <;> decide +kernel

private lemma units_504 : Nonempty (G (![2, 2, 6, 6]) ≃* (ZMod 504)ˣ) := by
  apply iso 504 _ (![55, 71, 5, 13]) <;> decide +kernel

private lemma classRows {m : ℕ} (h : m.totient = 144) :
    ∃ i : Fin 6, m ∈ mods i ∧ Nonempty (G (dims i) ≃* (ZMod m)ˣ) := by
  have H := exhaustive h; simp only [moduli, List.mem_cons, List.not_mem_nil, or_false] at H
  rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H |
      H | H <;>
    subst m
  · exact ⟨0, by decide +kernel, units_185⟩
  · exact ⟨0, by decide +kernel, units_370⟩
  · exact ⟨1, by decide +kernel, units_219⟩
  · exact ⟨1, by decide +kernel, units_292⟩
  · exact ⟨1, by decide +kernel, units_438⟩
  · exact ⟨2, by decide +kernel, units_273⟩
  · exact ⟨2, by decide +kernel, units_315⟩
  · exact ⟨2, by decide +kernel, units_364⟩
  · exact ⟨2, by decide +kernel, units_468⟩
  · exact ⟨2, by decide +kernel, units_546⟩
  · exact ⟨2, by decide +kernel, units_630⟩
  · exact ⟨3, by decide +kernel, units_285⟩
  · exact ⟨3, by decide +kernel, units_296⟩
  · exact ⟨3, by decide +kernel, units_304⟩
  · exact ⟨3, by decide +kernel, units_380⟩
  · exact ⟨3, by decide +kernel, units_432⟩
  · exact ⟨3, by decide +kernel, units_444⟩
  · exact ⟨3, by decide +kernel, units_540⟩
  · exact ⟨3, by decide +kernel, units_570⟩
  · exact ⟨4, by decide +kernel, units_456⟩
  · exact ⟨5, by decide +kernel, units_504⟩

end Totient144
open Totient144

/-- **The twenty-one moduli of totient 144 and their six unit groups.**

For a positive integer $m$, the group of units modulo $m$ has order 144 exactly for the
following moduli. Each tuple gives the orders of cyclic factors in their direct product.

* $(4,36)$: 185, 370.
* $(2,72)$: 219, 292, 438.
* $(2,6,12)$: 273, 315, 364, 468, 546, 630.
* $(2,2,36)$: 285, 296, 304, 380, 432, 444, 540, 570.
* $(2,2,2,18)$: 456.
* $(2,2,6,6)$: 504.

Source: Keith Conrad, [The Chinese Remainder Theorem](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf#page=5),
Corollary 4.2 and Examples 4.3–4.4, pp. 4–6, computes the totient of 540 and gives
restrictions for the inverse problem. The full fiber at 144 and its group isomorphisms
are derived here. -/
public theorem unit_group_types_of_totient_144 (m : ℕ) :
    let moduli : Fin 6 → List ℕ :=
      ![[185, 370], [219, 292, 438], [273, 315, 364, 468, 546, 630],
        [285, 296, 304, 380, 432, 444, 540, 570], [456], [504]]
    let factors : Fin 6 → Fin 4 → ℕ :=
      ![![1, 1, 4, 36], ![1, 1, 2, 72], ![1, 2, 6, 12], ![1, 2, 2, 36], ![2, 2, 2, 18],
        ![2, 2, 6, 6]]
    m.totient = 144 ↔
      ∃ i : Fin 6,
        m ∈ moduli i ∧
          Nonempty (((j : Fin 4) → Multiplicative (ZMod (factors i j))) ≃* (ZMod m)ˣ) := by
  change _ ↔ ∃ i : Fin 6, m ∈ mods i ∧ Nonempty (G (dims i) ≃* (ZMod m)ˣ)
  refine ⟨classRows, ?_⟩; rintro ⟨i, h, _⟩;
  exact (by decide +kernel : ∀ j : Fin 6, ∀ n ∈ mods j, n.totient = 144) i m h

end MetaMathlibExt
