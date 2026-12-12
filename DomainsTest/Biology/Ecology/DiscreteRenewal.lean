/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DiscreteRenewal

/-!
# Tests for the discrete renewal equations

Witnesses for the declarations of `Domains.Biology.Ecology.DiscreteRenewal` with the kernel that
gives `2` offspring at age `1` (`k(1) = 2`, `k(s) = 0` otherwise) and the input of one birth at time
`0` (`g(0) = 1`):

* the kernel satisfies A1–A3, with `ℛ₀ = 2` and the mean age `1`;
* the births `b(t) = 2^t` solve the renewal equation;
* the Euler–Lotka equation `k̄(ρ) = 1` has the root `ρ = 2`, and the limit of `ρ^{-t} b(t)` of
  Feller's theorem, `ḡ(ρ) / ∑ s k(s) ρ^{-s}`, is `1`, the value of `2^{-t} · 2^t`.
-/

open Finset
open Domains.Biology.Ecology.DiscreteRenewal

namespace DomainsTest.Biology.Ecology.DiscreteRenewal

/-- The kernel: `2` offspring at age `1`. -/
def kernel : ℕ → ℝ := fun s => if s = 1 then 2 else 0

/-- The input: one birth at time `0`. -/
def input : ℕ → ℝ := fun t => if t = 0 then 1 else 0

theorem summable_kernel : Summable fun s : ℕ => kernel (s + 1) := by
  refine summable_of_ne_finset_zero (s := {0}) fun s hs => ?_
  have : s ≠ 0 := by simpa using hs
  simp [kernel, this]

example : IsRenewalKernel kernel where
  nonneg t := by unfold kernel; split_ifs <;> norm_num
  exists_pos := ⟨1, le_rfl, by simp [kernel]⟩
  summable := summable_kernel
  not_periodic d hd := by simpa using hd 1 le_rfl (by simp [kernel])

theorem R₀_kernel : R₀ kernel = 2 := by
  unfold R₀
  rw [tsum_eq_single 0 (fun s hs => by simp [kernel, hs])]
  simp [kernel]

theorem kbar_kernel : kbar kernel 2 = 1 := by
  unfold kbar
  rw [tsum_eq_single 0 (fun s hs => by simp [kernel, hs])]
  simp [kernel]

theorem meanAgeAt_kernel : meanAgeAt kernel 2 = 1 := by
  unfold meanAgeAt
  rw [tsum_eq_single 0 (fun s hs => by simp [kernel, hs])]
  simp [kernel]

theorem gbar_input (ρ : ℝ) : gbar input ρ = 1 := by
  unfold gbar
  rw [tsum_eq_single 0 (fun t ht => by simp [input, ht])]
  simp [input]

/-- The births `2^t` solve the renewal equation with this kernel and input. -/
example : RenewalEq kernel input fun t => (2 : ℝ) ^ t := by
  intro t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [input]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [Finset.sum_eq_single 1]
    · simp [kernel, input, pow_succ]
      ring
    · intro s _ hne
      simp [kernel, hne]
    · intro h
      exfalso
      apply h
      simp

/-- The limit `ḡ(ρ) / ∑ s k(s) ρ^{-s}` of Feller's theorem at the root `ρ = 2` is `1`. -/
example : gbar input 2 / meanAgeAt kernel 2 = 1 := by
  rw [gbar_input, meanAgeAt_kernel]
  norm_num

end DomainsTest.Biology.Ecology.DiscreteRenewal
