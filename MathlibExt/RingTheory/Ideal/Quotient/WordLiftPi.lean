/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Word lift fibers over indexed products of quotients

The word-vanishing lift fiber of a tuple in the quotient by `Ideal.pi` is the dependent
product of the corresponding factor fibers. Only the word length is finite; the family
of rings need not be finite or nonempty.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Ideal.Quotient

variable {s L : Type*} {A : s → Type*} [∀ j, CommRing (A j)]

private def piQuotientMap (I : ∀ j, Ideal (A j)) : (∀ j, A j) →+* (∀ j, A j ⧸ I j) :=
  RingHom.pi (fun j ↦ (mk (I j)).comp (Pi.evalRingHom A j))

private theorem ker_piQuotientMap (I : ∀ j, Ideal (A j)) :
    RingHom.ker (piQuotientMap I) = Ideal.pi I := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_pi]
  constructor
  · intro h j
    exact eq_zero_iff_mem.mp (congrFun h j)
  · intro h
    exact funext fun j ↦ eq_zero_iff_mem.mpr (h j)

private theorem piQuotientMap_surjective (I : ∀ j, Ideal (A j)) :
    Function.Surjective (piQuotientMap I) := by
  intro q
  choose a ha using fun j ↦ mk_surjective (I := I j) (q j)
  exact ⟨a, funext ha⟩

/-- The quotient by the native indexed ideal is the product of the factor quotients. -/
@[no_expose]
def piIdealQuotientEquiv (I : ∀ j, Ideal (A j)) :
    (∀ j, A j) ⧸ Ideal.pi I ≃+* (∀ j, A j ⧸ I j) :=
  (Ideal.quotEquivOfEq (ker_piQuotientMap I).symm).trans
    (RingHom.quotientKerEquivOfSurjective (piQuotientMap_surjective I))

/-- The indexed quotient comparison applies the literal quotient map at each index. -/
@[simp]
theorem piIdealQuotientEquiv_mk (I : ∀ j, Ideal (A j)) (a : ∀ j, A j) (j : s) :
    piIdealQuotientEquiv I (mk (Ideal.pi I) a) j = mk (I j) (a j) := by
  unfold piIdealQuotientEquiv
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- An indexed product of square-zero ideals is square-zero. -/
theorem pi_ideal_sq_eq_bot (I : ∀ j, Ideal (A j)) (hI : ∀ j, I j ^ 2 = ⊥) :
    Ideal.pi I ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  apply Ideal.mem_bot.mpr
  funext j
  have hz := Ideal.mul_mem_mul ((Ideal.mem_pi I a).mp ha j) ((Ideal.mem_pi I b).mp hb j)
  rw [← pow_two, hI j, Ideal.mem_bot] at hz
  exact hz

/-- Projection and pairing identify the indexed product lift fiber with the factor fibers. -/
def wordLiftPiEquiv (k : ℕ) (I : ∀ j, Ideal (A j)) (q : L → (∀ j, A j) ⧸ Ideal.pi I) :
    {a : L → ∀ j, A j // (∀ i, mk (Ideal.pi I) (a i) = q i) ∧
      ∀ w : Fin (k + 1) → L, (∏ l, a (w l)) = 0} ≃
    (∀ j, {a : L → A j // (∀ i, mk (I j) (a i) = piIdealQuotientEquiv I (q i) j) ∧
      ∀ w : Fin (k + 1) → L, (∏ l, a (w l)) = 0}) where
  toFun a j := ⟨fun i ↦ a.1 i j, fun i ↦ by rw [← piIdealQuotientEquiv_mk, a.2.1 i],
    fun w ↦ by
      change (∏ l, Pi.evalRingHom A j (a.1 (w l))) = 0
      rw [← map_prod, a.2.2 w, map_zero]⟩
  invFun a := ⟨fun i j ↦ (a j).1 i, fun i ↦ by
    apply (piIdealQuotientEquiv I).injective
    funext j
    rw [piIdealQuotientEquiv_mk]
    exact (a j).2.1 i, fun w ↦ by
    funext j
    change Pi.evalRingHom A j (∏ l, fun p ↦ (a p).1 (w l)) = 0
    rw [map_prod]
    exact (a j).2.2 w⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

end Ideal.Quotient
