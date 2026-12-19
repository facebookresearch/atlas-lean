/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.NormNum

/-! # Principal Jacobi fibers at every residue -/

namespace MetaMathlibExt
open Finset

private noncomputable abbrev pairs (m c : ℕ) :=
  Nat.card {a : ZMod m // IsUnit a ∧ IsUnit ((c : ZMod m) - a)}

private lemma coord (n : ℕ) [NeZero n] (x : Fin n) : ZMod.finEquiv n x = (x.val : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact (Fin.cast_val_eq_self x).symm

private lemma crt (a b c : ℕ) (h : a.Coprime b) : pairs (a * b) c = pairs a c * pairs b c := by
  let E := ZMod.chineseRemainder h
  let T (m : ℕ) (x : ZMod m) := IsUnit x ∧ IsUnit ((c : ZMod m) - x)
  have e : {x // T (a * b) x} ≃ {x // T a x} × {x // T b x} :=
    (E.toEquiv.subtypeEquiv (q := fun x ↦ T a x.1 ∧ T b x.2) (by
      intro x; dsimp only [T]; rw [← isUnit_map_iff E x, ← isUnit_map_iff E (↑c - x),
        map_sub, map_natCast]; simp only [Prod.isUnit_iff]; tauto)).trans
      Equiv.subtypeProdEquivProd
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

private lemma localPairs (c p j : ℕ) (hp : p.Prime) :
    pairs (p ^ (j + 1)) c = p ^ j * (if p ∣ c then p - 1 else p - 2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let E := (finProdFinEquiv (m := p ^ j) (n := p)).trans
    ((finCongr (pow_succ p j).symm).trans (ZMod.finEquiv (p ^ (j + 1))).toEquiv)
  let π := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)
  have red (x : ZMod (p ^ (j + 1))) : IsUnit x ↔ π x ≠ 0 := by
    have Y := ZMod.isUnit_natCast_iff_not_dvd_pow (a := x.val) hp (Nat.succ_pos j)
    rw [ZMod.natCast_zmod_val] at Y
    rw [Y, ← ZMod.natCast_eq_zero_iff]
    have eq : π x = (x.val : ZMod p) := calc
         π x = π (x.val : ZMod (p ^ (j + 1))) := by rw [ZMod.natCast_zmod_val]
         _ = _ := map_natCast ..
    rw [eq]
  have perm (z : Fin (p ^ j) × Fin p) : π (E z) = (z.2.val : ZMod p) := by
    have V (y : Fin (p ^ (j + 1))) : ((ZMod.finEquiv _) y).val = y.val := by
      rw [coord, ZMod.val_cast_of_lt y.isLt]
    have H : (E z).val = z.2.val + p * z.1.val := V _
    rw [← ZMod.natCast_zmod_val (E z), map_natCast, H]; push_cast; simp
  let S := (univ.erase (0 : ZMod p)).erase (c : ZMod p)
  have equiv : {a : ZMod (p ^ (j + 1)) // IsUnit a ∧ IsUnit ((c : ZMod (p ^ (j + 1))) - a)} ≃
      Fin (p ^ j) × ↥S := by
    let U := E.symm.trans ((Equiv.refl _).prodCongr (ZMod.finEquiv p).toEquiv)
    let B := U.subtypeEquiv (p := fun a ↦ IsUnit a ∧ IsUnit ((c : ZMod _) - a))
      (q := fun z ↦ True ∧ z.2 ∈ S) (by
      intro x; rw [red, red, map_sub, map_natCast, sub_ne_zero]
      have H := perm (E.symm x); rw [E.apply_symm_apply] at H
      have V : (U x).2 = π x := by rw [H]; exact coord p _
      simp [S, V, ne_comm, and_comm])
    exact B.trans (Equiv.subtypeProdEquivProd.trans
      ((Equiv.subtypeUnivEquiv (fun _ ↦ trivial)).prodCongr (Equiv.refl _)))
  rw [pairs, Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard]
  congr 1; dsimp only [S]; by_cases H : p ∣ c
  · rw [ite_eq_left H, (ZMod.natCast_eq_zero_iff c p).mpr H]; simp
  · rw [ite_eq_right H,
      card_erase_of_mem (by simp [(ZMod.natCast_eq_zero_iff c p).not.mpr H])]
    simp; omega

/-- **The number of sums of two units depends on which primes divide the target.**
For $m\ge1$ and a nonnegative integer $c$ (representing the target residue), the number of
units $a$ modulo $m$ with $c-a$ also a unit is $\prod_{p^e\parallel m}p^{e-1}(p-\delta_p)$,
where $\delta_p=1$ if $p\mid c$ and $\delta_p=2$ otherwise. Modulo $45$ this is $24$, $18$, $12$
or $9$ according as $15\mid c$, only $3\mid c$, only $5\mid c$, or neither.

Source: K. Conrad, [*Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Theorem 3.17(1), pp. 9–10, and the proof of Theorem 3.15, pp. 8–9. The general target
and the four counts modulo $45$ are derived here. -/
public theorem principal_jacobi_fibers_over_composite_moduli (m c : ℕ) (hm : 0 < m) :
    let J (n : ℕ) := Nat.card {a : ZMod n // IsUnit a ∧ IsUnit ((c : ZMod n) - a)}
    J m = m.factorization.prod (fun p e ↦ p ^ (e - 1) * (if p ∣ c then p - 1 else p - 2)) ∧
    J 45 = (if 3 ∣ c then if 5 ∣ c then 24 else 18 else if 5 ∣ c then 12 else 9) := by
  let F (p e : ℕ) := p ^ (e - 1) * (if p ∣ c then p - 1 else p - 2)
  have formula (n : ℕ) (hn : 0 < n) : pairs n c = n.factorization.prod F := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one =>
      have : Nonempty {a : ZMod 1 // IsUnit a ∧ IsUnit ((c : ZMod 1) - a)} :=
        ⟨⟨1, isUnit_one, by rw [Subsingleton.elim ((c : ZMod 1) - 1) 1]; exact isUnit_one⟩⟩
      simp only [pairs, Nat.card_unique, Nat.factorization_one, Finsupp.prod_zero_index]
    | prime_pow p e hp he =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      rw [hp.factorization_pow, Finsupp.prod, Finsupp.support_single _ (Nat.succ_ne_zero _),
        prod_singleton, Finsupp.single_eq_same]
      exact localPairs c p j hp
    | coprime a b ha hb h A B =>
      rw [crt _ _ _ h, Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint
        (by simpa only [Nat.support_factorization] using h.disjoint_primeFactors), A (by omega),
        B (by omega)]
  refine ⟨formula m hm, ?_⟩; change pairs (3 ^ 2 * 5 ^ 1) c = _
  rw [crt _ _ _ (by decide), localPairs c 3 1 (by decide), localPairs c 5 0 (by decide)]
  split_ifs <;> decide

end MetaMathlibExt
