/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.ConsumerResourceInvasion

/-! Tests for finite consumer-resource models: the zero state is admissible and a state with a
negative abundance is not; at zero abundances the vector field is the chemical influx; the
boundary state has zero invader abundance and keeps the resident coordinates; and the resident
field reads the full field at the boundary state. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.ConsumerResourceInvasion

open Domains.Biology.Ecology.ConsumerResourceInvasion

example : (0 : State 2 1) ∈ admissibleStates 2 1 := by
  intro σ; simp

example : (fun _ => -1 : State 1 1) ∉ admissibleStates 1 1 := by
  intro h; have := h 0; norm_num at this

example {n m : ℕ} (growth : Fin n → State n m → ℝ) (dilution : Fin n → ℝ)
    (influx : Fin m → State n m → ℝ) (uptake : Fin m → Fin n → State n m → ℝ) (i : Fin m) :
    consumerResourceField growth dilution influx uptake 0 (Sum.inr i) = influx i 0 := by
  simp [consumerResourceField]

example {n m : ℕ} (growth : Fin n → State n m → ℝ) (dilution : Fin n → ℝ)
    (influx : Fin m → State n m → ℝ) (uptake : Fin m → Fin n → State n m → ℝ) (σ : Fin n) :
    consumerResourceField growth dilution influx uptake 0 (Sum.inl σ) = 0 := by
  simp [consumerResourceField]

example {n m : ℕ} (τ : Fin n) (r : ResidentState m τ) : boundaryState τ r (Sum.inl τ) = 0 := by
  simp [boundaryState]

example {n m : ℕ} (τ : Fin n) (r : ResidentState m τ) (σ : {σ : Fin n // σ ≠ τ}) :
    boundaryState τ r (Sum.inl σ.val) = r (Sum.inl σ) := by
  simp [boundaryState, σ.property]

example {n m : ℕ} (τ : Fin n) (r : ResidentState m τ) (i : Fin m) :
    boundaryState τ r (Sum.inr i) = r (Sum.inr i) := by
  simp [boundaryState]

example {n m : ℕ} (τ : Fin n) (F : State n m → State n m) (r : ResidentState m τ) (i : Fin m) :
    residentField τ F r (Sum.inr i) = F (boundaryState τ r) (Sum.inr i) := by
  simp [residentField]

end DomainsTest.Biology.Ecology.ConsumerResourceInvasion
