/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
open scoped BigOperators

namespace InformationTheory

private def residue {d : ℕ} (hd : 0 < d) (k : ℕ) : Fin d :=
  ⟨k % d, Nat.mod_lt _ hd⟩

private lemma residueAdd {d : ℕ} (hd : 0 < d) (k : ℕ) :
    residue hd (d + k) = residue hd k := by
  apply Fin.ext
  change (d + k) % d = k % d
  rw [Nat.add_mod]
  simp

private def lagMatch {A : Type*} (d n : ℕ) (w : Fin (d + n) → A) : Prop :=
  ∀ j : Fin n,
    w ⟨d + j.val, by have := j.isLt; omega⟩ = w ⟨j.val, by have := j.isLt; omega⟩

private lemma lagMatch_iff {A : Type*} {d n : ℕ} (hd : 0 < d)
    (w : Fin (d + n) → A) :
    lagMatch d n w ↔ ∀ i : Fin (d + n), w i = w ((residue hd i.val).castAdd n) := by
  constructor
  · intro h
    have reduceIndex (k : ℕ) : ∀ hk : k < d + n,
        w ⟨k, hk⟩ = w ((residue hd k).castAdd n) := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        by_cases h₀ : k < d
        · apply congrArg w
          apply Fin.ext
          exact (Nat.mod_eq_of_lt h₀).symm
        · let j := k - d
          have hj : j < n := by dsimp only [j]; omega
          have hlt : j < k := by dsimp only [j]; omega
          have hkj : k = d + j := by dsimp only [j]; omega
          have hr : residue hd k = residue hd j :=
            (congrArg (residue hd) hkj).trans (residueAdd hd j)
          calc
            w ⟨k, hk⟩ = w ⟨d + j, by omega⟩ := congrArg w (Fin.ext hkj)
            _ = w ⟨j, by omega⟩ := h ⟨j, hj⟩
            _ = w ((residue hd j).castAdd n) := ih j hlt (by omega)
            _ = w ((residue hd k).castAdd n) := by rw [hr]
    intro i
    exact reduceIndex i.val i.isLt
  · intro h j
    let x : Fin (d + n) := ⟨d + j.val, by have := j.isLt; omega⟩
    let y : Fin (d + n) := ⟨j.val, by have := j.isLt; omega⟩
    change w x = w y
    calc
      w x = w ((residue hd x.val).castAdd n) := h x
      _ = w ((residue hd y.val).castAdd n) :=
        congrArg (fun r : Fin d => w (r.castAdd n)) (residueAdd hd j.val)
      _ = w y := (h y).symm

-- Restriction to the seed is a bijection, not just an upper bound on word count.
private def seedEquiv (A : Type*) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (Fin d → A) ≃ {w : Fin (d + n) → A // lagMatch d n w} where
  toFun s := ⟨fun i => s (residue hd i.val), by
    intro j
    exact congrArg s (residueAdd hd j.val)⟩
  invFun w := fun r => w.val (r.castAdd n)
  left_inv s := by
    funext r
    change s (residue hd r.val) = s r
    exact congrArg s (Fin.ext (Nat.mod_eq_of_lt r.isLt))
  right_inv w := by
    apply Subtype.ext
    funext i
    exact (((lagMatch_iff hd w.val).mp w.property) i).symm

open Classical in
private lemma matchMass {A R : Type*} [Fintype A] [CommSemiring R]
    {d : ℕ} (hd : 0 < d) (n : ℕ) (p : A → R) :
    (∑ w ∈ univ.filter (lagMatch (A := A) d n), ∏ i, p (w i)) =
      ∏ r : Fin d, ∑ a : A,
        p a ^ (univ.filter (fun i : Fin (d + n) => residue hd i.val = r)).card := by
  classical
  let tag (i : Fin (d + n)) := residue hd i.val
  let size (r : Fin d) := (univ.filter (fun i : Fin (d + n) => tag i = r)).card
  let e := seedEquiv A hd n
  have groupWeight (s : Fin d → A) :
      (∏ i : Fin (d + n), p (s (tag i))) = ∏ r : Fin d, p (s r) ^ size r := by
    simpa only [size, Finset.prod_const, Function.comp_apply] using
      (Finset.prod_fiberwise' (univ : Finset (Fin (d + n))) tag
        (fun r => p (s r))).symm
  calc
    _ = ∑ w : {w : Fin (d + n) → A // lagMatch d n w}, ∏ i, p (w.val i) :=
      Finset.sum_subtype (p := lagMatch (A := A) d n) _ (fun w => by simp)
        (fun w : Fin (d + n) → A => ∏ i, p (w i))
    _ = ∑ s : Fin d → A, ∏ i : Fin (d + n), p (s (tag i)) :=
      (e.sum_comp (fun w => ∏ i, p (w.val i))).symm
    _ = ∑ s : Fin d → A, ∏ r : Fin d, p (s r) ^ size r :=
      Finset.sum_congr rfl fun s _ => groupWeight s
    _ = _ := (Fintype.prod_sum (fun r : Fin d => fun a : A => p a ^ size r)).symm

open Classical in
/-- **Fixed-lag back-references, including overlaps.**
Two length-`n` windows of one
word, starting at positions zero and `d > 0`, match exactly when the whole word is
obtained by repeating its first `d` letters. For an iid source of letter law `p`, the
match probability is the product of letter power sums, one per residue class modulo
`d`. Each exponent counts positions in that class. The weighted identity also holds
without normalization in any commutative semiring.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.8, proof of Theorem 13.5, p. 263, notes that a recurrence pointer
decodes the block from the known past even when the two occurrences overlap. The residue
characterization and exact iid mass at a prescribed lag are proved here. The lag is not
required to be the first return time.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_lag_word_match {A R : Type*} [Fintype A] [CommSemiring R]
    (d n : ℕ) (hd : 0 < d) (p : A → R) :
    let r := fun i : Fin (d + n) => (⟨i.val % d, Nat.mod_lt _ hd⟩ : Fin d)
    let good := fun w : Fin (d + n) → A => ∀ j : Fin n,
      w ⟨d + j.val, by have := j.isLt; omega⟩ = w ⟨j.val, by have := j.isLt; omega⟩
    (∀ w, good w ↔ ∀ i, w i = w ((r i).castAdd n)) ∧
    (∑ w ∈ univ.filter good, ∏ i, p (w i)) =
      ∏ j : Fin d, ∑ a : A, p a ^ (univ.filter (fun i => r i = j)).card := by
  classical
  intro r good
  refine ⟨fun w => lagMatch_iff hd w, ?_⟩
  convert matchMass hd n p using 1 <;> congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rfl

end InformationTheory
