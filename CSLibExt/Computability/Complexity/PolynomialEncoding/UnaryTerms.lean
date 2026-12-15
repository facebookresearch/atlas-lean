/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryScale

/-!
# Combining a fixed set of generated label counters

A finite instruction list adds fixed multiples of read-only unary counts into one destination.
Each coefficient is a constant of the program; only the counts are read from the machine state.
The exact run and bound preserve the register-length invariant needed by row generators.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- A read-only count register with a fixed nonnegative coefficient. -/
abbrev UnaryTerm (dest tmp : K) := {k : K // k ≠ dest ∧ k ≠ tmp} × ℕ

/-- Use repeated count copying to add the weighted terms. -/
noncomputable def addUnaryTerms (dest tmp : K) : List (UnaryTerm dest tmp) → Program K Unit
  | [] => pure ()
  | (src, c) :: ts => bind (scaleAddUnary src.val dest tmp c) (fun _ => addUnaryTerms dest tmp ts)

/-- The exact value contributed to the destination. -/
def unaryTermSum {dest tmp : K} (S : Store K) (terms : List (UnaryTerm dest tmp)) : ℕ :=
  (terms.map fun p => p.2 * (S p.1.val).length).sum

/-- The number of steps for the sequence, in the source count lengths. -/
def unaryTermBound {dest tmp : K} (S : Store K) (terms : List (UnaryTerm dest tmp)) : ℕ :=
  (terms.map fun p => p.2 * (2 * (S p.1.val).length + 2) + 1).sum + 1

/-- The exact affine write leaves all source counts and the temporary unchanged. -/
theorem addUnaryTerms_run (dest tmp : K) (hnt : dest ≠ tmp) (S : Store K)
    (terms : List (UnaryTerm dest tmp)) (b : ℕ) (hb : S dest = cnt true b) (ht : S tmp = [])
    (hs : ∀ p ∈ terms, S p.1.val = cnt true (S p.1.val).length) :
    Works (addUnaryTerms dest tmp terms) (unaryTermBound S terms) S
      (some ((), update S dest (cnt true (b + unaryTermSum S terms)))) := by
  induction terms generalizing S b with
  | nil =>
    simpa only [unaryTermBound, unaryTermSum, List.map_nil, List.sum_nil, Nat.zero_add,
      Nat.add_zero, addUnaryTerms, ← hb, update_eq_self] using pure_run () S
  | cons p ps ih =>
    obtain ⟨src, c⟩ := p
    let m := (S src.val).length
    let T := update S dest (cnt true (c * m + b))
    have hx := scaleAddUnary_run src.val dest tmp src.prop.1 src.prop.2 hnt
      c S m b (hs (src, c) List.mem_cons_self) hb ht
    have hp (p : UnaryTerm dest tmp) : T p.1.val = S p.1.val :=
      update_of_ne p.1.prop.1 _ _
    have ht₁ : T dest = cnt true (c * m + b) := update_self _ _ _
    have ht₂ : T tmp = [] := (update_of_ne hnt.symm _ _).trans ht
    have hrest := ih T (c * m + b) ht₁ ht₂ (fun p hp' => by
      rw [hp]
      exact hs p (List.mem_cons_of_mem _ hp'))
    have hlen : unaryTermBound T ps = unaryTermBound S ps := by
      unfold unaryTermBound
      simp only [hp]
    have hsum : unaryTermSum T ps = unaryTermSum S ps := by
      unfold unaryTermSum
      simp only [hp]
    have he : (c * m + b) + unaryTermSum T ps = b + unaryTermSum S ((src, c) :: ps) := by
      rw [hsum]
      change c * m + b + unaryTermSum S ps = b + (c * m + unaryTermSum S ps)
      ac_rfl
    have hstore : update T dest (cnt true ((c * m + b) + unaryTermSum T ps)) =
        update S dest (cnt true (b + unaryTermSum S ((src, c) :: ps))) := by
      rw [he]
      simp only [T, update_idem]
    rw [hlen, hstore] at hrest
    have h := bind_some (q := fun _ => addUnaryTerms dest tmp ps) hx hrest
    refine h.mono ?_
    simp only [unaryTermBound, List.map_cons, List.sum_cons, m, Nat.add_assoc]
    exact Nat.le_refl _

end Cslib.Complexity.PolynomialEncoding.StackWords
