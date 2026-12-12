/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic

/-!
# Rotation bills for binary runs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures disagreement at individual coordinates. The priced
substring rotations and their complete ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RunRotationPriceFibers
open Finset

/-- **Twice the priced disagreement from a one-step left rotation of a binary subword.**
In each nonempty monochromatic run, $e_i$ is the offset of its last site and offsets
range from zero to $e_i$. From a start in run $i$ to offset $z$ in run $i+k$, the
last site of each crossed run changes. The terminal site also changes if the first
and last bits are different. Doubling permits integer prices with no division.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines distance through coordinate discrepancies. This
weighted interval-rotation observation is defined here. -/
def bill (e : ℕ → ℕ) (w : ℕ → ℕ → ℤ) (i k z : ℕ) :=
  2*(∑ j∈range k,w (i+j) (e (i+j)))+(1-(-1:ℤ)^k)*w (i+k) z

/-- **Single-boundary rotations describe all ambiguity in the site prices.** Fix a
nonempty sequence of $n+1$ binary runs, including runs of a single site. Two price
assignments give identical observations on all intervals exactly when they do on
those crossing just one boundary. When there is at least one boundary, their difference
on every site after the first run is a single alternating run offset, with its initial
value fixed by the last site of the first run. Other sites in that first run are free.
At zero boundaries all rotations cost zero. Only in-range prices are constrained.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing sites.
The single-boundary test and alternating ambiguity of rotation prices are derived here. -/
theorem fibers (n : ℕ) (e : ℕ → ℕ) (w v : ℕ → ℕ → ℤ) :
    let all := ∀ i k,i+k≤n → ∀ z≤e (i+k),bill e w i k z=bill e v i k z
    let one := ∀ i<n,∀ z≤e (i+1),bill e w i 1 z=bill e v i 1 z
    let d := v 0 (e 0)-w 0 (e 0)
    let cond := ∀ i,i<n → ∀ z≤e (i+1),v (i+1) z-w (i+1) z=(-1:ℤ)^(i+1)*d
    (all ↔ one) ∧ (one ↔ cond) := by
  intro all one d cond
  have next (h : one) i (hi : i<n) z (hz : z≤e (i+1)) :
      v (i+1) z-w (i+1) z= -(v i (e i)-w i (e i)) := by
    have k := h i hi z hz; simp [bill] at k; omega
  have endp (h : one) i (hi : i≤n) : v i (e i)-w i (e i)=(-1:ℤ)^i*d := by
    induction i with
    | zero => simp [d]
    | succ i ih => rw [next h i (by omega) _ le_rfl,ih (by omega),pow_succ]; ring
  have condOf (h : one) : cond := by
    intro i hi z hz; rw [next h i hi z hz,endp h _ hi.le,pow_succ]; ring
  have allOf (h : cond) : all := by
    have E i (hi : i≤n) : v i (e i)-w i (e i)=(-1:ℤ)^i*d := by
      cases i with | zero => simp [d] | succ i => exact h i (by omega) _ le_rfl
    have block i k (hk : i+k≤n) :
        2*((∑ j∈range k,v (i+j) (e (i+j)))-(∑ j∈range k,w (i+j) (e (i+j))))=
        ((-1:ℤ)^i-(-1:ℤ)^(i+k))*d := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ,sum_range_succ]; have r := E (i+k) (by omega)
        have t := ih (by omega); rw [← Nat.add_assoc,pow_succ]; linear_combination t+2*r
    intro i k hk z hz; cases k with
    | zero => simp [bill]
    | succ k =>
      have s := block i (k+1) hk; have t := h (i+k) (by omega) z hz
      rw [Nat.add_assoc] at t
      have p : ((-1:ℤ)^(k+1))^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
      dsimp only [bill]; rw [pow_add (-1:ℤ) i (k+1)] at s t
      linear_combination -s-(1-(-1:ℤ)^(k+1))*t+(-1:ℤ)^i*d*p
  have short (h : all) : one := fun i hi z hz ↦ h i 1 (by omega) z hz
  exact ⟨⟨short,fun h ↦ allOf (condOf h)⟩,⟨condOf,fun h ↦ short (allOf h)⟩⟩

end MathlibExt.InformationTheory.RunRotationPriceFibers
