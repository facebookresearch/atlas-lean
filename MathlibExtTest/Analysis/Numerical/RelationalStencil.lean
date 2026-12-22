/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.RelationalStencil

open MathlibExt.Numerical.CFL

private def readAt (n j : ℕ) : ℕ := if n = 0 then j + 1 else 2 * j
private def reads (n j : ℕ) : Finset ℕ := {readAt n j}
private def step (n : ℕ) (u : ℕ → Bool) (j : ℕ) : Bool := u (readAt n j)

private theorem step_local (n : ℕ) : IsRelLocalStencil (fun j k => k ∈ reads n j) (step n) := by
  intro u v j h
  exact h _ (Finset.mem_singleton_self _)

-- The second update reads site 4 from the first update, which read initial site 5.
-- Following the dependencies in chronological order instead would give site 6.
private theorem depends_on_five : dependencySites reads 2 2 = {5} := by decide

example : 6 ∉ dependencySites reads 2 2 := by decide

example (u v : ℕ → Bool) (h : u 5 = v 5) : advance step 2 u 2 = advance step 2 v 2 := by
  apply advance_eq_of_agree_dependencySites step reads step_local
  intro k hk
  rw [depends_on_five, Finset.mem_singleton] at hk
  subst k
  exact h

example : advance step 2 (fun k => k == 5) 2 = true := rfl

-- At zero steps, the read set is the singleton at the observed site.
example (j : ℕ) : dependencySites reads 0 j = {j} := rfl
