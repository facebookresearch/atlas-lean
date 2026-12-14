/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Contracts.DynamicContracting

/-!
# Tests for the orthogonalized dynamic contracting model

A concrete environment instantiates every field, so the regularity assumptions are consistent:
one period, types uniform on `[0, 1]`, actions all of `ℝ`, and a signal that is identically
zero. Over it:

* the orthogonalization is the identity and `ψ` inverts it, on and off the interval;
* the two round trips and the uniqueness of the type with a given orthogonalized value hold in
  general, not only here;
* the truthful strategy reports the period's own orthogonalized type and takes the
  recommended action, and it is a benchmark strategy;
* the benchmark strategy set is a proper subset: a strategy that misreports in period `1` is
  not in it, so the benchmark definitions are weaker than the general ones and the implication
  between them runs one way only.
-/

namespace Domains.Economics.DynamicContracting

open MeasureTheory Set

set_option autoImplicit false

/-! ### A concrete environment -/

/-- One period, one decision coordinate, types uniform on `[0, 1]`, every real an admissible
action, and a signal that is always `0`. -/
noncomputable def uniformEnv : Environment 0 1 where
  lo := fun _ => 0
  hi := fun _ => 1
  act := fun _ => univ
  sig := fun _ => {0}
  dec := fun _ => univ
  G := fun _ θ _ _ _ => θ
  f := fun _ θ a => θ + a
  sigLaw := fun _ _ => Measure.dirac 0
  grossPayoff := fun _ _ _ _ => 0
  lo_lt_hi := fun _ => by norm_num
  act_isOpen := fun _ => isOpen_univ
  act_ordConnected := fun _ => ordConnected_univ
  act_nonempty := fun _ => univ_nonempty
  G_continuous := fun _ _ _ _ => continuousOn_id
  G_strictMonoOn := fun _ _ _ _ => strictMonoOn_id
  G_lo := fun _ _ _ _ => rfl
  G_hi := fun _ _ _ _ => rfl
  sigLaw_isProbabilityMeasure := fun _ _ => by infer_instance

/-- Its type interval is `[0, 1]`. -/
example : uniformEnv.types 0 = Icc (0 : ℝ) 1 := rfl

/-- Its orthogonalization is the identity. -/
example (θ : ℝ) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    uniformEnv.orth 0 θ h₁ h₂ h₃ = θ := rfl

/-- So `ψ` is the identity on `[0, 1]`. -/
example {e : ℝ} (he : e ∈ orthTypes) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    uniformEnv.typeOf 0 e h₁ h₂ h₃ = e := by
  have h := uniformEnv.orth_typeOf 0 he h₁ h₂ h₃
  exact h

/-- Off the interval `ψ` falls back to the lower endpoint, so it is total. -/
example (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    uniformEnv.typeOf 0 2 h₁ h₂ h₃ = 0 := by
  have hno : ¬ ∃ θ ∈ uniformEnv.types 0, uniformEnv.orth 0 θ h₁ h₂ h₃ = 2 := by
    rintro ⟨θ, hθ, hval⟩
    have hθ2 : θ = 2 := hval
    subst hθ2
    have : uniformEnv.hi 0 = 1 := rfl
    rw [Environment.types, this] at hθ
    exact absurd hθ.2 (by norm_num)
  unfold Environment.typeOf
  split
  · rename_i h
    exact absurd h hno
  · rfl

/-! ### The round trips hold in every environment -/

/-- `ψ` lands in the type interval. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) (e : ℝ)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.typeOf t e θp ap xp ∈ env.types t :=
  env.typeOf_mem t e θp ap xp

/-- The orthogonalization recovers the value `ψ` was given. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) {e : ℝ} (he : e ∈ orthTypes)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.orth t (env.typeOf t e θp ap xp) θp ap xp = e :=
  env.orth_typeOf t he θp ap xp

/-- `ψ` recovers the type it came from, so the type with a given orthogonalized value is
unique. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) {θ : ℝ} (hθ : θ ∈ env.types t)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.typeOf t (env.orth t θ θp ap xp) θp ap xp = θ :=
  env.typeOf_orth t hθ θp ap xp

/-! ### The truthful strategy -/

/-- It reports the period's own orthogonalized type. -/
example {T n : ℕ} (mech : DirectMechanism T n) (t : Fin (T + 1))
    (e : Fin (t.val + 1) → ℝ) (s : Fin t.val → ℝ) :
    (truthful mech).report t e s = e (Fin.last t.val) := rfl

/-- It takes the recommended action. -/
example {T n : ℕ} (mech : DirectMechanism T n) (t : Fin (T + 1))
    (e : Fin (t.val + 1) → ℝ) (s : Fin t.val → ℝ) :
    (truthful mech).action t e s = mech.action t e s := rfl

/-- It is a benchmark strategy. -/
example {T n : ℕ} (mech : DirectMechanism T n) : IsBenchmarkStrategy (truthful mech) :=
  isBenchmarkStrategy_truthful mech

/-! ### The benchmark strategy set is a proper subset -/

/-- A strategy that always reports `0`. -/
def zeroReport (T : ℕ) : AgentStrategy T where
  report := fun _ _ _ => 0
  action := fun _ _ _ => 0

/-- With two periods it is not a benchmark strategy: in period `1` it reports `0` rather than
the agent's own orthogonalized type. So the benchmark set is strictly smaller than the set of
all strategies, and benchmark incentive compatibility is strictly weaker. -/
theorem not_isBenchmarkStrategy_zeroReport : ¬ IsBenchmarkStrategy (zeroReport 1) := by
  intro h
  have := h 1 (by decide) (fun _ => 1) (fun _ => 0)
  norm_num [zeroReport] at this

/-- Incentive compatibility implies its benchmark form. -/
example {T n : ℕ} {env : Environment T n} {mech : DirectMechanism T n}
    (h : env.IsIncentiveCompatible mech) : env.IsBenchmarkIncentiveCompatible mech :=
  h.benchmark

/-- Implementability implies its benchmark form. -/
example {T n : ℕ} {env : Environment T n} {mech : DirectMechanism T n}
    (h : env.IsImplementable mech) : env.IsBenchmarkImplementable mech :=
  h.benchmark

/-! ### Axiom audit -/

#print axioms Environment
#print axioms Environment.orth
#print axioms Environment.typeOf
#print axioms Environment.typeOf_mem
#print axioms Environment.orth_typeOf
#print axioms Environment.typeOf_orth
#print axioms Environment.exists_orth_eq
#print axioms DirectMechanism
#print axioms AgentStrategy
#print axioms truthful
#print axioms Environment.histories
#print axioms Environment.signalLaw
#print axioms orthLaw
#print axioms Environment.expectedPayoff
#print axioms Environment.IsIncentiveCompatible
#print axioms Environment.IsImplementable
#print axioms IsBenchmarkStrategy
#print axioms Environment.IsBenchmarkIncentiveCompatible
#print axioms Environment.IsBenchmarkImplementable
#print axioms isBenchmarkStrategy_truthful
#print axioms not_isBenchmarkStrategy_zeroReport
#print axioms uniformEnv

end Domains.Economics.DynamicContracting
