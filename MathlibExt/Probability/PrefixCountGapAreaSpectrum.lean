/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Prefix-count sampling and cumulative area uncertainty

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average. The
deterministic cumulative-count sampling model and its sharp uncertainty are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PrefixCountGapAreaSpectrum

/-- **Excess area in a binary prefix-count gap.** Relative to putting all zeros before
all ones, each one contributes one extra unit for every zero still to come. This is
the cumulative prefix-count area beyond the minimum with the two block counts fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates the oracle average problem. This
cumulative-count area is defined here. -/
def area : List Bool → ℕ
  | [] => 0
  | false::w => area w
  | true::w => w.count false+area w

/-- **Possible total excess areas after prefix counts have been inspected.** A gap
stores the number of ones and zeros between two consecutive boundary observations.
Each gap may arrange its bits independently, and the measured excesses add.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for an estimate of an average. The
deterministic boundary observations and the excess-area model are defined here. -/
def fits : List (ℕ × ℕ) → ℕ → Prop
  | [], k => k=0
  | (a,b)::g, k => ∃ w : List Bool,w.count true=a ∧ w.count false=b ∧
      ∃ t,fits g t ∧ k=area w+t

/-- **All areas in the boundary interval occur and its midpoint is minimax.** For any
finite gap list of nonnegative integer counts, the compatible excesses are exactly
the integers from zero through the sum of the within-gap products. In particular the
smallest possible uniform absolute error of a real estimate is half that sum. This
includes pure gaps with no uncertainty and the empty stream.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan studies estimation by querying an oracle. The
exact ambiguity and sharp deterministic error for prefix-count inspections are proved here. -/
theorem spectrum (g : List (ℕ × ℕ)) :
    let width := (g.map (fun h ↦ h.1*h.2)).sum
    (∀ k, fits g k ↔ k≤width) ∧
      (∀ k,fits g k → |(k:ℝ)-(width:ℝ)/2|≤(width:ℝ)/2) ∧
      ∀ r : ℝ,∃ k,fits g k ∧ (width:ℝ)/2≤|(k:ℝ)-r| := by
  have tf (n : ℕ) : (List.replicate n false).count true=0 := by
    induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,ih]
  have ft (n : ℕ) : (List.replicate n true).count false=0 := by
    induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,ih]
  have upper (w : List Bool) : area w≤w.count true*w.count false := by
    induction w with
    | nil => simp [area]
    | cons b w ih => cases b <;> simp [area,Nat.add_mul,Nat.mul_add] <;> omega
  have gap (a b k : ℕ) (le : k ≤ a * b) :
      ∃ w : List Bool, w.count true = a ∧ w.count false = b ∧ area w = k := by
    induction a generalizing b k with
    | zero =>
      have z : k=0 := by simpa using le
      refine ⟨List.replicate b false,tf _,by simp,?_⟩; subst k
      induction b with | zero => rfl | succ b ih => simpa [List.replicate_succ,area] using ih
    | succ a ih =>
      by_cases h : b≤k
      · obtain ⟨w,wa,wb,eq⟩ := ih b (k-b) (by rw [Nat.succ_mul] at le; omega)
        exact ⟨true::w,by simp [wa],by simp [wb],by simp [area,wb,eq]; omega⟩
      · let v := List.replicate (b-k) false++true::List.replicate k false
        have zeros (n : ℕ) : area (List.replicate n false)=0 := by
          induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ,area] using ih
        have front (n : ℕ) (L : List Bool) : area (List.replicate n false++L)=area L := by
          induction n with | zero => rfl | succ n ih => simpa [List.replicate_succ,area] using ih
        have tail (n : ℕ) (L : List Bool) : area (L++List.replicate n true)=area L := by
          induction L with
          | nil => simp only [List.nil_append,area]; induction n with
                   | zero => rfl
                   | succ n ih => simp [List.replicate_succ,area,ft,ih]
          | cons c L ih => cases c <;> simp [area,ih,ft]
        refine ⟨v++List.replicate a true,?_,?_,?_⟩
        · simp [v,tf]
        · simp [v,ft]; omega
        · rw [tail]; simp [v,front,area,zeros]
  let W := fun L : List (ℕ × ℕ) ↦ (L.map (fun h ↦ h.1*h.2)).sum
  have full (L : List (ℕ × ℕ)) k : fits L k ↔ k≤W L := by
    induction L generalizing k with
    | nil => simp [fits,W]
    | cons p L ih =>
      rcases p with ⟨a,b⟩; change _ ↔ k≤a*b+W L; constructor
      · rintro ⟨w,wa,wb,j,h,rfl⟩; have h' := upper w; rw [wa,wb] at h'
        exact Nat.add_le_add h' ((ih j).mp h)
      · intro h; let z := min k (a*b); obtain ⟨w,wa,wb,eq⟩ := gap a b z (min_le_right ..)
        exact ⟨w,wa,wb,k-z,(ih _).mpr (by dsimp [z]; omega),by rw [eq]; dsimp [z]; omega⟩
  change (∀ k, fits g k ↔ k≤W g) ∧ _; refine ⟨full g,?_,?_⟩
  · intro k h; have le : (k:ℝ)≤W g := by exact_mod_cast (full g k).mp h
    change |(k : ℝ) - (W g : ℝ) / 2| ≤ (W g : ℝ) / 2
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro r; change ∃ k,fits g k ∧ (W g:ℝ)/2≤|(k:ℝ)-r|
    by_cases h : r≤(W g:ℝ)/2
    · exact ⟨W g,(full g _).mpr le_rfl,by linarith [le_abs_self ((W g:ℝ)-r)]⟩
    · exact ⟨0,(full g _).mpr (Nat.zero_le _),by simp; linarith [le_abs_self r]⟩

end MathlibExt.Probability.PrefixCountGapAreaSpectrum
