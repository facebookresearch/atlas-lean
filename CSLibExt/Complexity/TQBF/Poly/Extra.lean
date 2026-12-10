/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.Poly.List

/-!
# More maps computed through raw encodings

Powers with a fixed exponent, Cantor pairing `Nat.pair`, `List.length` and `List.getD` on bit
lists, computed through raw encodings (`PolyRep`).
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Poly

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Computability

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

@[fun_prop]
theorem polyRep_pow {f : α → ℕ} (hf : PolyRep f) (d : ℕ) : PolyRep (fun a => f a ^ d) := by
  induction d with
  | zero => simpa using polyRep_const (α := α) 1
  | succ d ih => simpa [pow_succ] using polyRep_mul ih hf

theorem pair_eq_cond (a b : ℕ) :
    Nat.pair a b = cond (decide (a < b)) (b * b + a) (a * a + a + b) := by
  unfold Nat.pair
  by_cases h : a < b <;> simp [h]

@[fun_prop]
theorem polyRep_pair_nat {f g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => Nat.pair (f a) (g a)) := by
  simp only [pair_eq_cond]
  fun_prop

/-- **One step of counting.** Increment the counter. -/
def lenG (p : (Bool × ℕ) × α) : ℕ := p.1.2 + 1

omit [BitstringEncoding α] in
theorem lenG_foldl (l : List α) (k : ℕ) :
    l.foldl (fun t a => lenG ((false, t), a)) k = k + l.length := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp only [lenG, List.length_cons]
    omega

@[fun_prop]
theorem polyRep_length [Inhabited β] {f : α → List β} (hf : PolyRep f) :
    PolyRep (fun a => (f a).length) := by
  have hg : PolyRep (lenG (α := β)) := by unfold lenG; fun_prop
  have hfold := polyRep_foldl hg (2 * Polynomial.X + 1) (fun e t l i hi => by
    have he : e = false ∨ e = true := by cases e <;> simp
    have : (List.take i l).foldl (fun t a => lenG ((e, t), a)) t = t + (List.take i l).length := by
      have := lenG_foldl (List.take i l) t
      simpa only [lenG] using this
    rw [this, length_encode_nat]
    have h1 := length_encodeNat_le_add (a := t + (List.take i l).length) (k := t)
      (W := l.length) (by simp only [List.length_take]; omega)
    have h2 := length_le_encode l
    simp only [length_encode_prod, length_encode_nat, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    omega)
  have hinit : PolyRep (fun a => ((false, 0, f a) : Bool × ℕ × List β)) := by fun_prop
  refine polyRep_of_eq (polyRep_comp hfold hinit) (fun a => ?_)
  simp only
  have := lenG_foldl (f a) 0
  simpa only [lenG, Nat.zero_add] using this

/-- **One step of indexing.** On ((index $p$, (counter $k$, result $r$)), bit $a$): increment $k$
and replace $r$ by $a$ when $k = p$. -/
def getG (p : (ℕ × (ℕ × Bool)) × Bool) : ℕ × Bool :=
  (p.1.2.1 + 1, cond (decide (p.1.2.1 = p.1.1)) p.2 p.1.2.2)

theorem getG_foldl (p : ℕ) (l : List Bool) (k : ℕ) (r : Bool) :
    l.foldl (fun t a => getG ((p, t), a)) (k, r) =
      (k + l.length, if k ≤ p ∧ p < k + l.length then l.getD (p - k) false else r) := by
  induction l generalizing k r with
  | nil => simp; omega
  | cons a l ih =>
    rw [List.foldl_cons]
    have e : getG ((p, (k, r)), a) = (k + 1, cond (decide (k = p)) a r) := rfl
    rw [e, ih]
    simp only [List.length_cons, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    by_cases hk : k = p
    · subst hk
      simp
    · simp only [hk, decide_false, Bool.cond_false]
      by_cases h : k + 1 ≤ p ∧ p < k + 1 + l.length
      · rw [ite_eq_left h, ite_eq_left (by omega)]
        obtain ⟨j, hj⟩ : ∃ j, p - k = j + 1 := ⟨p - k - 1, by omega⟩
        rw [hj, show p - (k + 1) = j by omega]
        simp
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem polyRep_getDNat : PolyRep (fun q : List Bool × ℕ => q.1.getD q.2 false) := by
  have hg : PolyRep getG := by unfold getG; fun_prop
  have hfold := polyRep_foldl hg (3 * Polynomial.X + 2) (fun e t l i hi => by
    rcases t with ⟨k, r⟩
    rw [getG_foldl]
    have h1 := length_encodeNat_le_add (a := k + (List.take i l).length) (k := k)
      (W := l.length) (by simp only [List.length_take]; omega)
    have h2 := length_le_encode l
    simp only [length_encode_prod, length_encode_nat, length_encode_bool, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega)
  have hinit : PolyRep (fun q : List Bool × ℕ => ((q.2, (0, false), q.1) :
      ℕ × (ℕ × Bool) × List Bool)) := by fun_prop
  refine polyRep_of_eq (polyRep_snd (polyRep_comp hfold hinit)) (fun q => ?_)
  rcases q with ⟨l, p⟩
  simp only
  rw [getG_foldl]
  simp only [Nat.zero_add, zero_le, true_and, Nat.sub_zero]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

@[fun_prop]
theorem polyRep_getD {f : α → List Bool} {g : α → ℕ} (hf : PolyRep f) (hg : PolyRep g) :
    PolyRep (fun a => (f a).getD (g a) false) :=
  polyRep_comp polyRep_getDNat (polyRep_pair hf hg)

end Cslib.Complexity.TQBF.Poly
