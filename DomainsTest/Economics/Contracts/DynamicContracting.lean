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

`pageEnv` instantiates every field of `Environment`, so the regularity assumptions are
consistent: types uniform on `[0, 1]`, every real an admissible action and decision, a uniform
signal, and a gross payoff supplied by the caller. Over it:

* the orthogonalization is the identity, `ψ` inverts it, and `ψ` falls back to the lower
  endpoint off the interval;
* the three round trips hold in every environment;
* the information timing is pinned: the decision of a period is computed from the *reports*
  and not from the types, the type of period `1` is computed from period `0`'s action and
  decision, and the signal kernel of period `1` is evaluated at period `1`'s own type and
  action;
* a constant gross payoff with no payment gives every strategy the same expected payoff, so
  that mechanism is incentive compatible;
* the benchmark strategy set is a proper subset, so its definitions are strictly weaker.
-/

namespace Domains.Economics.DynamicContracting

open MeasureTheory Set

set_option autoImplicit false

/-! ### A concrete environment -/

instance unitIntervalProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Types uniform on `[0, 1]`, every real an admissible action and decision, a uniform signal,
and the gross payoff `u`. -/
noncomputable def pageEnv (T n : ℕ)
    (u : (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) →
      (Fin (T + 1) → Fin n → ℝ) → ℝ)
    (hu : ∀ s x, ContDiff ℝ 1
      (fun p : (Fin (T + 1) → ℝ) × (Fin (T + 1) → ℝ) => u p.1 p.2 s x)) :
    Environment T n where
  lo := fun _ => 0
  hi := fun _ => 1
  act := fun _ => univ
  sig := fun _ => univ
  dec := fun _ => univ
  G := fun _ θ _ _ _ => θ
  f := fun _ θ a => θ + a
  sigLaw := fun _ => ProbabilityTheory.Kernel.const ℝ (volume.restrict (Icc 0 1))
  density := fun _ _ _ _ _ => 1
  grossPayoff := u
  lo_lt_hi := fun _ => by norm_num
  act_isOpen := fun _ => isOpen_univ
  act_ordConnected := fun _ => ordConnected_univ
  act_nonempty := fun _ => univ_nonempty
  G_contDiff := fun _ => contDiff_fst
  hasDerivAt_G := fun _ _ _ _ _ _ => hasDerivAt_id _
  density_pos := fun _ _ _ _ _ _ => one_pos
  G_lo := fun _ _ _ _ => rfl
  G_hi := fun _ _ _ _ => rfl
  f_contDiff := fun _ => by
    have h1 : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
    have h2 : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd
    exact ContDiff.add h1 h2
  grossPayoff_contDiff := hu
  sigLaw_isMarkovKernel := fun _ => by infer_instance
  sigLaw_nullSingleton := fun _ _ => by
    rw [ProbabilityTheory.Kernel.const_apply]
    infer_instance
  sigLaw_sig := fun _ _ => by simp

/-- The payoff that is constant at `c`. -/
noncomputable def constPayoff (T n : ℕ) (c : ℝ) :
    (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) → (Fin (T + 1) → ℝ) →
      (Fin (T + 1) → Fin n → ℝ) → ℝ :=
  fun _ _ _ _ => c

theorem constPayoff_contDiff (T n : ℕ) (c : ℝ) (s : Fin (T + 1) → ℝ)
    (x : Fin (T + 1) → Fin n → ℝ) :
    ContDiff ℝ 1
      (fun p : (Fin (T + 1) → ℝ) × (Fin (T + 1) → ℝ) => constPayoff T n c p.1 p.2 s x) :=
  contDiff_const

/-- The one-period environment with the constant payoff `c`. -/
noncomputable def constEnv (c : ℝ) : Environment 0 1 :=
  pageEnv 0 1 (constPayoff 0 1 c) (constPayoff_contDiff 0 1 c)

/-- Its type interval is `[0, 1]`. -/
example (c : ℝ) : (constEnv c).types 0 = Icc (0 : ℝ) 1 := rfl

/-- Its orthogonalization is the identity. -/
example (c θ : ℝ) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    (constEnv c).orth 0 θ h₁ h₂ h₃ = θ := rfl

/-- So `ψ` is the identity on `[0, 1]`. -/
example (c : ℝ) {e : ℝ} (he : e ∈ orthTypes) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    (constEnv c).typeOf 0 e h₁ h₂ h₃ = e :=
  (constEnv c).orth_typeOf 0 he h₁ h₂ h₃

/-- Off the interval `ψ` falls back to the lower endpoint, so it is total. -/
example (c : ℝ) (h₁ h₂ : Fin 0 → ℝ) (h₃ : Fin 0 → Fin 1 → ℝ) :
    (constEnv c).typeOf 0 2 h₁ h₂ h₃ = 0 := by
  have hno : ¬ ∃ θ ∈ (constEnv c).types 0, (constEnv c).orth 0 θ h₁ h₂ h₃ = 2 := by
    rintro ⟨θ, hθ, hval⟩
    have hθ2 : θ = 2 := hval
    subst hθ2
    have hhi : (constEnv c).hi 0 = 1 := rfl
    rw [Environment.types, hhi] at hθ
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
unique — this is where the positive density earns its place. -/
example {T n : ℕ} (env : Environment T n) (t : Fin (T + 1)) {θ : ℝ} (hθ : θ ∈ env.types t)
    (θp ap : Fin t.val → ℝ) (xp : Fin t.val → Fin n → ℝ) :
    env.typeOf t (env.orth t θ θp ap xp) θp ap xp = θ :=
  env.typeOf_orth t hθ θp ap xp

/-! ### The information timing -/

section Timing

variable (env : Environment 1 1) (mech : DirectMechanism 1 1) (strat : AgentStrategy 1)
  (e : Fin 2 → ℝ)

/-- **The decision of period `0` is computed from the report, not from the type.** Swapping the
reports for the types in `histories` would break this. -/
example (s : Fin 1 → ℝ) :
    (env.histories mech strat e 1 s).2.2.1 (Fin.last 0) =
      mech.decision 0 (Fin.snoc Fin.elim0 (strat.report 0
        (fun i => e ⟨i.val, by omega⟩) (fun i => s i.castSucc))) s := by
  rfl

/-- **The type of period `0` is `ψ` of its own orthogonalized type**, with the empty
histories. -/
example (s : Fin 1 → ℝ) :
    (env.histories mech strat e 1 s).2.2.2 (Fin.last 0) =
      env.typeOf 0 (e 0) Fin.elim0 Fin.elim0 Fin.elim0 := by
  rfl

/-- **The type of period `1` is computed from period `0`'s action and decision**, in that
order: `ψ 1` receives the earlier types, then the earlier actions, then the earlier decisions.
Swapping the past-action and past-decision arguments would break this. -/
example (s : Fin 2 → ℝ) :
    (env.histories mech strat e 2 s).2.2.2 (Fin.last 1) =
      env.typeOf 1 (e 1)
        (env.histories mech strat e 1 (fun i => s i.castSucc)).2.2.2
        (env.histories mech strat e 1 (fun i => s i.castSucc)).2.1
        (env.histories mech strat e 1 (fun i => s i.castSucc)).2.2.1 := by
  rfl

/-- **The signal kernel of period `1` is evaluated at period `1`'s own type and action.**
Using period `0`'s instead would break this. -/
example :
    env.signalLaw mech strat e 2 =
      (env.signalLaw mech strat e 1).bind (fun s =>
        (env.sigLaw 1 (env.f 1
            (env.typeOf 1 (e 1)
              (env.histories mech strat e 1 s).2.2.2
              (env.histories mech strat e 1 s).2.1
              (env.histories mech strat e 1 s).2.2.1)
            (strat.action 1 (fun i => e ⟨i.val, by omega⟩) s))).map (Fin.snoc s)) := by
  rfl

end Timing

/-! ### A computed expected payoff, and an incentive-compatible mechanism -/

/-- The mechanism that decides `0`, recommends `0` and charges nothing. -/
def zeroMech (T n : ℕ) : DirectMechanism T n where
  decision := fun _ _ _ => fun _ => 0
  action := fun _ _ _ => 0
  payment := fun _ _ => 0

/-- With a zero gross payoff and no payment, every strategy earns `0`, whatever the measures
in the two integrals are. -/
theorem expectedPayoff_constEnv (e₀ : ℝ) (strat : AgentStrategy 0) :
    (constEnv 0).expectedPayoff (zeroMech 0 1) strat e₀ = 0 := by
  unfold Environment.expectedPayoff
  simp only [constEnv, pageEnv, constPayoff, zeroMech, sub_zero, integral_zero]

/-- So that mechanism is incentive compatible: no strategy beats the truthful one when every
strategy earns the same. -/
theorem isIncentiveCompatible_constEnv :
    (constEnv 0).IsIncentiveCompatible (zeroMech 0 1) := by
  intro e₀ _ strat _ _
  rw [expectedPayoff_constEnv, expectedPayoff_constEnv]

/-! ### The truthful strategy and the benchmark set -/

/-- The truthful strategy reports the period's own orthogonalized type. -/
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
#print axioms Environment.G_continuousOn
#print axioms Environment.G_strictMonoOn
#print axioms DirectMechanism
#print axioms AgentStrategy
#print axioms truthful
#print axioms Environment.histories
#print axioms Environment.signalLaw
#print axioms orthLaw
#print axioms orthLawTail
#print axioms Environment.expectedPayoff
#print axioms Environment.IsWellFormed
#print axioms Environment.IsAdmissible
#print axioms Environment.HasIntegrablePayoff
#print axioms Environment.IsIncentiveCompatible
#print axioms Environment.IsImplementable
#print axioms IsBenchmarkStrategy
#print axioms Environment.IsBenchmarkIncentiveCompatible
#print axioms Environment.IsBenchmarkImplementable
#print axioms isBenchmarkStrategy_truthful
#print axioms not_isBenchmarkStrategy_zeroReport
#print axioms pageEnv
#print axioms expectedPayoff_constEnv
#print axioms isIncentiveCompatible_constEnv

end Domains.Economics.DynamicContracting
