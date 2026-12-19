/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact fixed-length distortion when errors must be declared as erasures -/

namespace InformationTheory

open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool
private abbrev Report (n : ℕ) := Fin n → Option Bool

private def erased {n : ℕ} (z : Report n) : ℕ :=
  (Finset.univ.filter fun i => z i = none).card

private def fiberSize {n k : ℕ} (f : Word n → Word k) (m : Word k) : ℕ :=
  (Finset.univ.filter fun x => f x = m).card

private def letters : Option Bool → Finset Bool
  | none => Finset.univ
  | some b => {b}

private theorem fiber_bound {n k : ℕ} (f : Word n → Word k) (g : Word k → Report n)
    (valid : ∀ x i, g (f x) i = none ∨ g (f x) i = some (x i)) (m : Word k) :
    fiberSize f m ≤ 2 ^ erased (g m) := by
  classical
  let box := Fintype.piFinset fun i => letters (g m i)
  have sub : (Finset.univ.filter fun x => f x = m) ⊆ box := by
    intro x hx
    have hfx := (Finset.mem_filter.mp hx).2
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := valid x i
    rw [hfx] at h
    rcases h with h | h <;> simp [h, letters]
  have count (i : Fin n) :
      (letters (g m i)).card = if g m i = none then 2 else 1 := by
    cases h : g m i <;> simp [letters]
  calc
    fiberSize f m ≤ box.card := Finset.card_le_card sub
    _ = 2 ^ erased (g m) := by
      rw [show box = Fintype.piFinset (fun i => letters (g m i)) from rfl,
        Fintype.card_piFinset]
      simp_rw [count]
      rw [Finset.prod_ite]
      simp [erased, Finset.prod_const]

private theorem sum_fibers {n k : ℕ} (f : Word n → Word k) (w : Word k → ℕ) :
    (∑ m, fiberSize f m * w m) = ∑ x, w (f x) := by
  classical
  calc
    _ = ∑ m : Word k, ∑ x : Word n, if f x = m then w m else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      simp [fiberSize]
    _ = ∑ x : Word n, ∑ m : Word k, if f x = m then w m else 0 := Finset.sum_comm
    _ = _ := by simp

-- A fiber of size c with a erased coordinates fits into a cube of size 2^a.
-- This integer supporting inequality is sufficient at the target t erasures.
private theorem fiber_allowance {c a : ℕ} (hc : c ≤ 2 ^ a) (t : ℕ) :
    c * (t + 1) ≤ c * a + 2 ^ t := by
  by_cases h : a ≤ t
  · let s := t - a
    have ht : a + s = t := by dsimp [s]; omega
    have powers (d : ℕ) : d + 1 ≤ 2 ^ d := by
      induction d with
      | zero => decide
      | succ d ih => rw [pow_succ]; omega
    have hs : c * (s + 1) ≤ 2 ^ t := calc
      _ ≤ 2 ^ a * 2 ^ s := Nat.mul_le_mul hc (powers s)
      _ = 2 ^ t := by rw [← pow_add, ht]
    calc
      c * (t + 1) = c * a + c * (s + 1) := by rw [← ht]; ring
      _ ≤ _ := Nat.add_le_add_left hs _
  · exact (Nat.mul_le_mul_left c (show t + 1 ≤ a by omega)).trans (Nat.le_add_right _ _)

private theorem prefix_code (k t : ℕ) :
    ∃ (f : Word (k + t) → Word k) (g : Word k → Report (k + t)),
      (∀ x i, g (f x) i = none ∨ g (f x) i = some (x i)) ∧
      ∀ x, erased (g (f x)) = t := by
  let f := fun (x : Word (k + t)) (i : Fin k) => x (Fin.castAdd t i)
  let g := fun (m : Word k) =>
    Fin.append (fun i : Fin k => some (m i)) (fun _ : Fin t => (none : Option Bool))
  refine ⟨f, g, ?_, ?_⟩
  · intro x i
    induction i using Fin.addCases <;> simp [g, f, Fin.append_left, Fin.append_right]
  · intro x
    calc
      erased (g (f x)) =
          ∑ i : Fin (k + t), if g (f x) i = none then (1 : ℕ) else 0 := by
            simp [erased, Finset.sum_boole]
      _ = t := by
        rw [Fin.sum_univ_add]
        simp [g, Fin.append_left, Fin.append_right]

/-- **Exact erasure distortion at a fixed binary message budget.**
For uniform source words of length `k+t`, store `k` bits. A decoder returns either a bit
or an erasure at each position and must never return an incorrect bit. There is a code
with exactly `t` erasures on every input. Every valid code incurs at least `2^(k+t) * t`
erasures in total over the source words. It attains equality exactly when each message has
a fiber of size `2^t` and erases `t` coordinates. In particular the minimum expected number
of erasures is `t`, including at zero rate and at full rate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.8, p. 546, asks for the zero-rate threshold and rate–distortion
function for fair bits when erasure costs one and an incorrect reproduction costs infinity.
Here the uniform source charges every word, so finite distortion requires correctness on every
nonerased coordinate. The finite-block optimum and its equality criterion are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fixed_length_erasure_distortion (k t : ℕ) :
    let E := fun z : Fin (k + t) → Option Bool => (Finset.univ.filter fun i => z i = none).card
    let valid := fun (f : (Fin (k + t) → Bool) → Fin k → Bool)
        (g : (Fin k → Bool) → Fin (k + t) → Option Bool) =>
      ∀ x i, g (f x) i = none ∨ g (f x) i = some (x i)
    (∃ f g, valid f g ∧ ∀ x, E (g (f x)) = t) ∧
      ∀ f g, valid f g →
        2 ^ (k + t) * t ≤ ∑ x, E (g (f x)) ∧
        ((∑ x, E (g (f x))) = 2 ^ (k + t) * t ↔
          ∀ m, E (g m) = t ∧ (Finset.univ.filter fun x => f x = m).card = 2 ^ t) := by
  classical
  intro E valid
  refine ⟨prefix_code k t, ?_⟩
  intro f g hv
  let c := fiberSize f
  let a := fun m => E (g m)
  let N := 2 ^ (k + t)
  let L := fun m => c m * (t + 1)
  let U := fun m => c m * a m + 2 ^ t
  have hc (m) : c m ≤ 2 ^ a m := fiber_bound f g hv m
  have hpt (m) : L m ≤ U m := fiber_allowance (hc m) t
  have hcSum : ∑ m, c m = N := by
    simpa [c, N, Fintype.card_fun] using sum_fibers f (fun _ => 1)
  have hL : (∑ m, L m) = N * (t + 1) := by
    dsimp only [L]
    rw [← Finset.sum_mul, hcSum]
  have hpow : (∑ _m : Word k, 2 ^ t) = N := by
    simp [N, Word, pow_add]
  have hU : (∑ m, U m) = (∑ x, a (f x)) + N := by
    dsimp only [U]
    rw [Finset.sum_add_distrib, hpow, sum_fibers f a]
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun m _ => hpt m
  rw [hL, hU, Nat.mul_add, Nat.mul_one] at htotal
  change N * t ≤ (∑ x, a (f x)) ∧
    ((∑ x, a (f x)) = N * t ↔ ∀ m, a m = t ∧ c m = 2 ^ t)
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have he : (∑ m, L m) = ∑ m, U m := by rw [hL, hU, heq]; ring
    have tight (m) : L m = U m :=
      (Finset.sum_eq_sum_iff_of_le (fun j _ => hpt j)).mp he m (Finset.mem_univ _)
    have hsmall (m) : a m ≤ t := by
      by_contra h
      have hmul := Nat.mul_le_mul_left (c m) (show t + 1 ≤ a m by omega)
      have hpos : 0 < 2 ^ t := by positivity
      have hh : c m * (t + 1) = c m * a m + 2 ^ t := tight m
      omega
    have hcap (m) : c m ≤ 2 ^ t :=
      (hc m).trans (Nat.pow_le_pow_right (by decide) (hsmall m))
    have hec : (∑ m, c m) = ∑ _m : Word k, 2 ^ t := hcSum.trans hpow.symm
    intro m
    have hcm := (Finset.sum_eq_sum_iff_of_le (fun j _ => hcap j)).mp hec m (Finset.mem_univ _)
    refine ⟨le_antisymm (hsmall m) ?_, hcm⟩
    by_contra h
    have hlt : (2 : ℕ) ^ a m < 2 ^ t := Nat.pow_lt_pow_right (by decide) (by omega)
    have hle := hc m
    omega
  · intro hall
    simp [hall, N]

end InformationTheory
