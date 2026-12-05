/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.Tactic.Ring

/-!
# Ideals above a prime in a product of valuation domains

In a product `∏ i, V i` of commutative rings in which divisibility is total (e.g. valuation rings),
the ideals containing a fixed prime ideal form a chain.

## Main declarations

* `Ideal.IsPrime.le_total_of_le_of_pi_dvd_total`
-/

@[expose] public section

namespace Ideal.IsPrime

/-- In `∏ i, V i` with divisibility total in each `V i`, any two ideals containing a prime `p` are
comparable. -/
theorem le_total_of_le_of_pi_dvd_total
    {ι : Type*}
    (V : ι → Type*)
    [∀ i, CommRing (V i)]
    (hval : ∀ i (x y : V i), x ∣ y ∨ y ∣ x)
    (p : Ideal (∀ i, V i))
    (hp : p.IsPrime) :
    ∀ A B : Ideal (∀ i, V i),
      p ≤ A → p ≤ B → A ≤ B ∨ B ≤ A := by
  classical
  intro A B hpA hpB
  by_cases hAB : A ≤ B
  · exact Or.inl hAB
  · right
    have hex : ∃ a : (∀ i, V i), a ∈ A ∧ a ∉ B := by
      by_contra h
      apply hAB
      intro x hx
      by_contra hxb
      exact h ⟨x, hx, hxb⟩
    obtain ⟨a, haA, haB⟩ := hex
    intro b hbB
    let e : ∀ i, V i := fun i => if a i ∣ b i then 1 else 0
    let c : ∀ i, V i := fun i =>
      if h : a i ∣ b i then Classical.choose h else 0
    let d : ∀ i, V i := fun i =>
      if h : a i ∣ b i then 0
      else Classical.choose ((hval i (a i) (b i)).resolve_left h)
    have heb : e * b = a * c := by
      funext i
      by_cases h : a i ∣ b i
      · simpa [e, c, h] using (Classical.choose_spec h)
      · simp [e, c, h]
    have hca : (1 - e) * a = b * d := by
      funext i
      by_cases h : a i ∣ b i
      · simp [e, d, h]
      · simpa [e, d, h] using
          (Classical.choose_spec ((hval i (a i) (b i)).resolve_left h))
    have hezero : e * (1 - e) = 0 := by
      funext i
      by_cases h : a i ∣ b i <;> simp [e, h]
    have hezero_mem : e * (1 - e) ∈ p := by
      rw [hezero]
      exact p.zero_mem
    rcases hp.mem_or_mem hezero_mem with heP | hOneP
    · exfalso
      apply haB
      have heaB : e * a ∈ B := by
        simpa [mul_comm] using B.mul_mem_left a (hpB heP)
      have hcompaB : (1 - e) * a ∈ B := by
        rw [hca]
        simpa [mul_comm] using B.mul_mem_left d hbB
      have hdecomp : e * a + (1 - e) * a = a := by
        ring
      rw [← hdecomp]
      exact B.add_mem heaB hcompaB
    · have hebA : e * b ∈ A := by
        rw [heb]
        simpa [mul_comm] using A.mul_mem_left c haA
      have hcompbA : (1 - e) * b ∈ A := by
        simpa [mul_comm] using A.mul_mem_left b (hpA hOneP)
      have hdecomp : e * b + (1 - e) * b = b := by
        ring
      rw [← hdecomp]
      exact A.add_mem hebA hcompbA

end Ideal.IsPrime
