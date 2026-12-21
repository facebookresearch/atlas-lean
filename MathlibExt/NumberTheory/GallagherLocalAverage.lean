/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# The finite mean of the prime-tuple local factors

Average over all ordered tuples modulo a squarefree integer: repetitions are allowed.
A single local factor averages to one by counting a residue avoided by every entry.
The Chinese remainder theorem makes these finite averages independent.

## References

* K. S. Kedlaya, *Prime k-tuples*, §§1–2, pp. 1–3,
  <https://kskedlaya.org/18.785/k-tuples.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

private noncomputable def fac {k p : ℕ} (h : Fin k → ZMod p) : ℚ :=
  (1 - ((univ.image h).card:ℚ)/p)/(1-1/(p:ℚ))^k

private lemma mean (k p : ℕ) (hp : p.Prime) [NeZero p] :
    ∑ h : Fin k → ZMod p, fac h = (p:ℚ)^k := by
  classical
  have cnt (h : Fin k → ZMod p) : p - (univ.image h).card =
      ∑ a : ZMod p, if ∀ i, h i ≠ a then 1 else 0 := by
    rw [← Finset.card_filter]; suffices (univ.filter (fun a ↦ ∀ i, h i ≠ a)) =
        (univ.image h)ᶜ by rw [this,Finset.card_compl,ZMod.card]
    ext a; simp
  have miss (a : ZMod p) : ∑ h : Fin k → ZMod p, (if ∀ i, h i ≠ a then 1 else 0 : ℕ) =
      (p-1)^k := by
    rw [← Finset.card_filter,← Fintype.card_coe]
    let e : {h : Fin k → ZMod p // ∀ i, h i ≠ a} ≃ (Fin k → {b : ZMod p // b ≠ a}) :=
      { toFun := fun h i ↦ ⟨h.val i,h.property i⟩
        invFun := fun b ↦ ⟨fun i ↦ (b i).val,fun i ↦ (b i).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_fun,Fintype.card_subtype_compl,ZMod.card] using Fintype.card_congr e
  have sumMiss : ∑ h : Fin k → ZMod p, (p-(univ.image h).card) = p*(p-1)^k := by
    simp_rw [cnt]; rw [sum_comm]; simp [miss,ZMod.card]
  have calcF (h : Fin k → ZMod p) : fac h =
      ((p-(univ.image h).card:ℕ):ℚ)/p/(1-1/(p:ℚ))^k := by
    have le : (univ.image h).card ≤ p := (card_le_univ _).trans_eq (ZMod.card _)
    have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [fac,Nat.cast_sub le,sub_div,div_self h0]
  simp_rw [calcF,div_eq_mul_inv]
  rw [← sum_mul,← sum_mul,← Nat.cast_sum,sumMiss]; push_cast [Nat.cast_sub hp.one_le]
  have h0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:ℚ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.one_lt.ne')
  rw [show 1-1*(p:ℚ)⁻¹ = (p-1)/p by field_simp,div_pow]
  field_simp

open scoped Classical in
/-- **Mean one for the finite product of prime-tuple local factors.**
For a positive squarefree integer $M$ and ordered tuple $H$ of $k$ residues modulo $M$,
let $v_p(H)$ count the distinct entries after reduction modulo $p$. As $H$ ranges over all
$M^k$ tuples, the product over $p\mid M$ of $(1-v_p(H)/p)/(1-1/p)^k$ has average one.

Source: K. S. Kedlaya, *Prime k-tuples*, §§1–2, pp. 1–3, MIT 18.785, Spring 2007,
<https://kskedlaya.org/18.785/k-tuples.pdf>. The notes define the factors and display the
identities (3)–(4) in Gallagher's proof sketch. The one-prime mean is (3) minus (4) divided by
$p$. The squarefree-modulus mean is the computation of $A(d)$ that Exercise 5 asks for. The
infinite-product asymptotic is not formalized here. -/
public theorem gallagher_local_average (M k : ℕ) [NeZero M] (hM : Squarefree M) :
    (∑ h : Fin k → ZMod M, ∏ p : M.primeFactors,
      (1 - ((univ.image (fun i ↦ ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property)
        (ZMod p.val) (h i))).card : ℚ)/p.val) / (1-1/(p.val:ℚ))^k) = (M:ℚ)^k := by
  classical
  let I := ↥M.primeFactors
  let a (p : I) := p.val
  have pos (p : I) : NeZero (a p) := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  have hprod : (∏ p : I, a p) = M := by
    exact (Finset.prod_attach _ id).trans (Nat.prod_primeFactors_of_squarefree hM)
  let e : ZMod M ≃+* ((p : I) → ZMod (a p)) := (ZMod.ringEquivCongr hprod.symm).trans
    (ZMod.prodEquivPi a (fun p q h ↦
      (Nat.prime_of_mem_primeFactors p.property).coprime_iff_not_dvd.mpr
      (fun hd ↦ h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq
        (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property)).mp hd)))))
  let E : (Fin k → ZMod M) ≃ ((p : I) → Fin k → ZMod (a p)) :=
    (Equiv.piCongrRight (fun _ ↦ e.toEquiv)).trans (Equiv.piComm _)
  have pr (p : I) (x : ZMod M) : e x p =
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) x :=
    congrArg (fun F : ZMod M →+* ZMod p.val ↦ F x) (Subsingleton.elim
      ((Pi.evalRingHom _ p).comp e.toRingHom) _)
  let v (h : (p : I) → Fin k → ZMod (a p)) := ∏ p, fac (h p)
  simp_rw [← pr]
  change (∑ h, v (E h)) = _
  rw [Equiv.sum_comp E v]; dsimp [v]
  rw [← Fintype.piFinset_univ (α := I),← Finset.prod_univ_sum]
  calc _ = ∏ p : I, (a p:ℚ)^k := Finset.prod_congr rfl (fun p _ ↦ mean k (a p)
             (Nat.prime_of_mem_primeFactors p.property))
       _ = _ := by
         rw [Finset.prod_pow,← Nat.cast_prod,hprod]

end MathlibExt.NumberTheory
