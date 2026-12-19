/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Isolation depth of prefix hash addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan uses
pairwise collision bounds for static perfect hashing. Here independent full addresses are
supplied, and the prefix isolation tail and truncated depth are calculated exactly.
-/

@[expose] public section
namespace MathlibExt.Probability.PrefixHashIsolationDepth
open Finset
variable {H B : Type*} [Fintype H] [DecidableEq B]

/-- **Matched prefix mass.** A finite full-address law gives each target address a
probability of sharing its current prefix with one independently drawn competitor. Prefixes
at different levels need not be equally likely or have the same number of continuations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan studies
collisions of finite hash outputs. This bucket mass is conditional on the distinguished full
address. -/
noncomputable def bucket (p : H → ℝ) (f : H → B) (a : H) := ∑ h with f h=f a,p h

/-- **A level still needs refinement.** Among $n$ independent competitors at least one
has the same visible label as the distinguished address. This definition does not assume
that full addresses are distinct; exact duplicates can remain unresolved at the depth cap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source checks
clashes for a static table. This indicator concerns only the bucket containing the target. -/
def busy {n : ℕ} (f : H → B) (a : H) (v : Fin n → H) := ∃ i,f (v i)=f a

open Classical in
/-- **Isolation tail and clipped search cost.** From a normalized finite address law,
take a target and $n$ independent competitors with that same law. For any finite list of
prefix maps, the expected number of levels at which the target is not isolated is the sum
of explicit marginal probabilities. Each is one minus the average of the target bucket's
avoidance probability raised to $n$. For nested levels this count is the number of ambiguous
levels before isolation, capped by the supplied depth. No independence between levels is
used; nonnegative address masses are required for a probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan bounds the
chance of any collision using pair information. The exact target-specific isolation tail uses
fully independent draws here. -/
theorem levels (p : H → ℝ) (norm : ∑ h, p h = 1) (n L : ℕ) (f : Fin L → H → B) :
    (∑ a, ∑ v : Fin n → H,p a*(∏ i,p (v i))*(∑ k : Fin L,if busy (f k) a v then 1 else 0))=
      ∑ k : Fin L, (1-∑ a,p a*(1-bucket p (f k) a)^n) := by
  classical
  have total : (∑ v : Fin n → H,∏ i,p (v i))=1 := by rw [← Fintype.prod_sum]; simp [norm]
  have avoid (k : Fin L) (a : H) :
      (∑ v : Fin n → H, if busy (f k) a v then 0 else ∏ i,p (v i))=(1-bucket p (f k) a)^n := by
    let w := fun h ↦ if f k h=f k a then 0 else p h
    have eq (v : Fin n → H) : (∏ i,w (v i))=if busy (f k) a v then 0 else ∏ i,p (v i) := by
      by_cases h : busy (f k) a v
      · obtain ⟨i,hi⟩ := h; rw [ite_eq_left (show busy (f k) a v from ⟨i,hi⟩)]
        exact prod_eq_zero (mem_univ i) (by simp [w,hi])
      · rw [ite_eq_right h]; apply prod_congr rfl; intro i _; exact ite_eq_right (fun e ↦ h ⟨i,e⟩)
    simp_rw [← eq]; rw [← Fintype.prod_sum]
    have part : (∑ h,w h)=1-bucket p (f k) a := by
      unfold bucket; rw [← norm,sum_filter,← sum_sub_distrib]; apply sum_congr rfl
      intro h _; dsimp [w]; split_ifs <;> ring
    simp [part]
  have localMass k a : (∑ v : Fin n → H,(∏ i,p (v i))*(if busy (f k) a v then 1 else 0))=
      1-(1-bucket p (f k) a)^n := by
    rw [← avoid k a]; conv_rhs => lhs; rw [← total]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro v _; split_ifs <;> ring
  simp_rw [mul_sum]; rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset H))
    (t := (univ : Finset (Fin L)))]; rw [sum_comm]; apply sum_congr rfl; intro k _
  rw [sum_comm]; conv_rhs => lhs; rw [← norm]
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
  simp_rw [mul_assoc,← mul_sum,localMass]; ring

end MathlibExt.Probability.PrefixHashIsolationDepth
