/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.LocalSampling

/-!
# Tests for locally samplable distributions

* A machine that outputs `false` without reading the seed evaluates the constant family in three
  steps, so the constant family is a local sampler and its distribution under a uniform key is
  locally samplable.
* No family with outputs of positive length is a local sampler for the zero time bound: every
  evaluation needs at least one step.
* Two seeds that agree at address `i` give the identity sampler's evaluation of bit `i` the same
  result.
* The uniform distribution on `N`-bit strings is locally samplable within `7 * (N.size + 1)` steps,
  through the record's two characterizations.
-/

@[expose] public section

namespace Cslib.LocallySamplableDistributionsWanted.Tests

open Cslib.Computability.RandomAccess

/-- Two stacks of bits; the only label pushes `false` to the output stack and halts. -/
abbrev constTM : Turing.FinTM2 where
  K := Fin 2
  kDecidableEq := inferInstanceAs (DecidableEq (Fin 2))
  Γ := fun _ => Bool
  k₀ := 0
  k₁ := 1
  Λ := Fin 1
  σ := Bool
  main := 0
  initialState := false
  m := fun _ => .push 1 (fun _ => false) .halt
  Γk₀Fin := inferInstanceAs (Fintype Bool)

/-- A random-access machine that outputs `false` and reads no seed address. -/
def constMachine : RandomAccessMachine where
  tm := constTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  finiteAlphabet := fun _ => inferInstanceAs (Finite Bool)
  addressStack := 0
  addressAlphabet := Equiv.refl Bool
  readLabel := fun _ => none

/-- On every input and seed, the constant machine halts after three steps with output `false`
and an empty transcript. -/
theorem eval_constMachine (m : ℕ) (k : Fin m → Bool) (N i : ℕ) :
    eval constMachine m k N i 3 = some (false, []) := rfl

-- The constant family, keyed by seeds of length `N`, is a local sampler within three steps, and
-- its distribution under a uniform key is locally samplable.
example :
    locallySamplableDistributions.localSampler (fun N => N) (fun _ => 3) (fun _ _ _ => false) ∧
      locallySamplableDistributions.locallySamplable (fun _ => 3) fun N =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool)).map fun _ _ => false :=
  locallySamplableDistributions.keyed _ _ _
    ⟨constMachine, fun N k i => ⟨[], eval_constMachine N k N i⟩⟩

-- Every evaluation needs at least one step.
example (M : RandomAccessMachine) (m : ℕ) (r : Fin m → Bool) (N i : ℕ) :
    eval M m r N i 0 = none := rfl

-- No family with outputs of positive length is a local sampler for the zero time bound.
example (m : ℕ → ℕ) (S : (N : ℕ) → (Fin (m N) → Bool) → (Fin N → Bool)) :
    ¬ locallySamplableDistributions.localSampler m (fun _ => 0) S := by
  rw [locallySamplableDistributions.sampler_iff]
  rintro ⟨M, hM⟩
  obtain ⟨qs, h⟩ := hM 1 (fun _ => false) 0
  exact Option.some_ne_none _ (h.symm.trans rfl)

-- Seeds that agree at address `i` give the identity sampler's evaluation of bit `i` the same bit
-- and the same transcript.
example (N : ℕ) (r r' : Fin N → Bool) (i : Fin N) (h : r i = r' i) :
    ∃ M : RandomAccessMachine,
      eval M N r N i.val (7 * (N.size + 1)) = some (r i, [i.val]) ∧
        eval M N r' N i.val (7 * (N.size + 1)) = some (r i, [i.val]) := by
  obtain ⟨M, hM⟩ := exists_eval_identity
  refine ⟨M, hM N r i, locallySamplableDistributions.read_locality M N r r' N i.val _ _ _
    (hM N r i) ?_⟩
  intro j hj
  rw [List.mem_singleton] at hj
  subst hj
  simp [seedOracle, h]

-- The uniform distribution on `N`-bit strings is locally samplable within `7 * (N.size + 1)`
-- steps, as the image of the identity sampler.
example :
    locallySamplableDistributions.locallySamplable (fun N => 7 * (N.size + 1))
      fun N => Cslib.Probability.PMF.uniformOfFintype (Fin N → Bool) := by
  obtain ⟨M, hM⟩ := exists_eval_identity
  rw [locallySamplableDistributions.distribution_iff]
  exact ⟨fun N => N, fun _ r => r,
    (locallySamplableDistributions.sampler_iff _ _ _).2 ⟨M, fun N r i => ⟨_, hM N r i⟩⟩,
    fun _ => (PMF.map_id _).symm⟩

end Cslib.LocallySamplableDistributionsWanted.Tests
