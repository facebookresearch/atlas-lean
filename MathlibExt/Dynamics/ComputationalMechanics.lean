/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Defs

/-!
# Causal states and the epsilon-machine of a process

For a process over an alphabet `S`, a predictive kernel `κ` sends each past
`{i : ℤ // i < 0} → S` to a law on futures `{i : ℤ // 0 ≤ i} → S`. Two pasts are causally
equivalent when they have the same predictive law, and the causal states are the classes of
this equivalence. The epsilon-machine on the causal states emits a symbol `a` from the state of
a past `p` with probability `κ_p{f : f₀ = a}`, moves to the state of `p` extended by `a` when
that probability is nonzero, and has no `a`-transition when it is zero.

* `epsilonMachine`: the epsilon-machine of a predictive kernel.
* `epsilonMachine_prob`, `epsilonMachine_step_of_prob_ne_zero` and
  `epsilonMachine_step_of_prob_eq_zero`: its emission probabilities and transitions. The middle
  one needs the kernel to be compatible with past extension (`PredictiveCompatible`).

Source: C. R. Shalizi and J. P. Crutchfield, "Computational mechanics: Pattern and prediction,
structure and simplicity", _Journal of Statistical Physics_ 104 (2001), no. 3–4, 817–879
(https://doi.org/10.1023/A:1010388907793), Definitions 5, 8, 9, and 12 and Lemma 5.
-/

@[expose] public section

namespace MathlibExt.Dynamics.ComputationalMechanics

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The pasts of a process over `S`: its values at the negative times. -/
abbrev Past (S : Type*) := {i : ℤ // i < 0} → S

/-- The futures of a process over `S`: its values at the nonnegative times. -/
abbrev Future (S : Type*) := {i : ℤ // 0 ≤ i} → S

/-- A predictive kernel `κ` is consistent with a process `μ` on `ℤ → S` when it is a version of
the conditional distribution of the future given the past: for measurable sets `A` of pasts and
`B` of futures, the joint law of past and future gives `A × B` the mass
`∫⁻ p in A, κ p B` against the law of the past. -/
def PredictiveConsistent (S : Type*) [MeasurableSpace S] (μ : Measure (ℤ → S))
    (κ : Kernel (Past S) (Future S)) : Prop :=
  let split : (ℤ → S) → Past S × Future S :=
    fun x => (fun i => x i.val, fun j => x j.val)
  let joint := μ.map split
  ∀ (A : Set (Past S)) (B : Set (Future S)), MeasurableSet A → MeasurableSet B →
    joint (Set.prod A B) = ∫⁻ p in A, κ p B ∂joint.fst

/-- Causal equivalence of pasts: two pasts are equivalent when `κ` gives them the same law on
futures. -/
def causalSetoid (S : Type*) [MeasurableSpace S]
    (κ : Kernel (Past S) (Future S)) : Setoid (Past S) where
  r := fun p p' => κ p = κ p'
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The causal states of `κ`: the classes of causally equivalent pasts. -/
abbrev CausalStates (S : Type*) [MeasurableSpace S]
    (κ : Kernel (Past S) (Future S)) :=
  Quotient (causalSetoid S κ)

/-- The past `p` extended by the symbol `a` at time `-1`, its earlier values moved back one
step. -/
def extendPast (S : Type*) (p : Past S) (a : S) : Past S :=
  fun i => if h : (i.val + 1) < 0 then p ⟨i.val + 1, h⟩ else a

/-- The left shift on futures, dropping the value at time `0`. -/
def shiftFuture (S : Type*) (f : Future S) : Future S :=
  fun j => f ⟨j.val + 1, by have h := j.property; omega⟩

/-- A predictive kernel is compatible with past extension when, whenever
`κ_p{f : f₀ = a} ≠ 0`, the law `κ_{p·a}` is `κ_p` conditioned on `{f : f₀ = a}` and pushed
forward by the left shift on futures. -/
def PredictiveCompatible (S : Type*) [MeasurableSpace S]
    (κ : Kernel (Past S) (Future S)) : Prop :=
  ∀ (p : Past S) (a : S) (B : Set (Future S)), MeasurableSet B →
    (κ p) {f | f ⟨0, le_refl 0⟩ = a} ≠ 0 →
    (κ (extendPast S p a)) B * (κ p) {f | f ⟨0, le_refl 0⟩ = a}
      = (κ p) ((shiftFuture S ⁻¹' B) ∩ {f | f ⟨0, le_refl 0⟩ = a})

/-- A symbol-labeled machine on the states `State`: from each state, each symbol has an emission
probability `prob` and an optional next state `step`. -/
structure EpsilonMachine (S State : Type*) where
  /-- The state reached on reading a symbol, if any. -/
  step : State → S → Option State
  /-- The probability of emitting a symbol from a state. -/
  prob : State → S → ℝ≥0∞

variable {S : Type*} [MeasurableSpace S]

/-- The probability that the next symbol is `a`, from a causal state: `κ_p{f : f₀ = a}` for any
past `p` of the state. -/
noncomputable def causalProb (κ : Kernel (Past S) (Future S)) (q : CausalStates S κ) (a : S) :
    ℝ≥0∞ :=
  Quotient.liftOn q (fun p => κ p {f | f ⟨0, le_refl 0⟩ = a})
    (fun _ _ (h : κ _ = κ _) => by rw [h])

open scoped Classical in
/-- **The epsilon-machine of a predictive kernel.** On the causal states of `κ`, the machine
emits `a` from the state `[p]` with probability `κ_p{f : f₀ = a}`. When that probability is
nonzero it moves to the state of a representative past of `[p]` extended by `a`, which is
`[p·a]` when `κ` is compatible with past extension (`epsilonMachine_step_of_prob_ne_zero`), and
when it is zero the machine has no `a`-transition.

Source: C. R. Shalizi and J. P. Crutchfield, "Computational mechanics: Pattern and prediction,
structure and simplicity", _Journal of Statistical Physics_ 104 (2001), no. 3–4, 817–879
(https://doi.org/10.1023/A:1010388907793), Definitions 5, 8, 9, and 12 and Lemma 5. -/
noncomputable def epsilonMachine (κ : Kernel (Past S) (Future S)) :
    EpsilonMachine S (CausalStates S κ) where
  prob q a := causalProb κ q a
  step q a := if causalProb κ q a = 0 then none else some (Quotient.mk _ (extendPast S q.out a))

/-- The epsilon-machine emits `a` from the state of `p` with probability `κ_p{f : f₀ = a}`. -/
theorem epsilonMachine_prob (κ : Kernel (Past S) (Future S)) (p : Past S) (a : S) :
    (epsilonMachine κ).prob (Quotient.mk _ p) a = (κ p) {f | f ⟨0, le_refl 0⟩ = a} :=
  rfl

/-- Where its emission probability is nonzero, the epsilon-machine moves from a state `q` on `a`
to the state of the representative past of `q` extended by `a`. -/
theorem epsilonMachine_step_out (κ : Kernel (Past S) (Future S)) (q : CausalStates S κ) (a : S)
    (h : (epsilonMachine κ).prob q a ≠ 0) :
    (epsilonMachine κ).step q a = some (Quotient.mk _ (extendPast S q.out a)) := by
  simp only [epsilonMachine] at h ⊢
  simp [h]

/-- Pasts with the same predictive law keep the same predictive law after extension by a symbol
of nonzero probability, for a finite kernel compatible with past extension. -/
theorem kernel_extendPast_eq (κ : Kernel (Past S) (Future S)) [IsFiniteKernel κ]
    (hcompat : PredictiveCompatible S κ) {p p' : Past S} (hpp : κ p = κ p') (a : S)
    (h : (κ p) {f | f ⟨0, le_refl 0⟩ = a} ≠ 0) :
    κ (extendPast S p a) = κ (extendPast S p' a) := by
  have h' : (κ p') {f | f ⟨0, le_refl 0⟩ = a} ≠ 0 := hpp ▸ h
  have ht : (κ p) {f | f ⟨0, le_refl 0⟩ = a} ≠ ∞ := measure_ne_top _ _
  ext B hB
  have e1 := hcompat p a B hB h
  have e2 := hcompat p' a B hB h'
  rw [← hpp] at e2
  have e : κ (extendPast S p a) B * (κ p) {f | f ⟨0, le_refl 0⟩ = a}
      = κ (extendPast S p' a) B * (κ p) {f | f ⟨0, le_refl 0⟩ = a} := by
    rw [e1, e2]
  calc κ (extendPast S p a) B
      = κ (extendPast S p a) B * (κ p) {f | f ⟨0, le_refl 0⟩ = a}
          * ((κ p) {f | f ⟨0, le_refl 0⟩ = a})⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h ht, mul_one]
    _ = κ (extendPast S p' a) B * (κ p) {f | f ⟨0, le_refl 0⟩ = a}
          * ((κ p) {f | f ⟨0, le_refl 0⟩ = a})⁻¹ := by rw [e]
    _ = κ (extendPast S p' a) B := by
        rw [mul_assoc, ENNReal.mul_inv_cancel h ht, mul_one]

/-- For a finite kernel compatible with past extension, the epsilon-machine moves from the state
of `p` on a symbol `a` of nonzero probability to the state of `p` extended by `a`. -/
theorem epsilonMachine_step_of_prob_ne_zero (κ : Kernel (Past S) (Future S)) [IsFiniteKernel κ]
    (hcompat : PredictiveCompatible S κ) (p : Past S) (a : S)
    (h : (epsilonMachine κ).prob (Quotient.mk _ p) a ≠ 0) :
    (epsilonMachine κ).step (Quotient.mk _ p) a =
      some (Quotient.mk _ (extendPast S p a)) := by
  rw [epsilonMachine_step_out κ _ a h]
  have hout : κ (Quotient.out (Quotient.mk (causalSetoid S κ) p)) = κ p :=
    Quotient.mk_out (s := causalSetoid S κ) p
  rw [epsilonMachine_prob] at h
  have h' : (κ (Quotient.out (Quotient.mk (causalSetoid S κ) p)))
      {f | f ⟨0, le_refl 0⟩ = a} ≠ 0 := by
    rw [hout]; exact h
  exact congrArg some (Quotient.sound (kernel_extendPast_eq κ hcompat hout a h'))

/-- The epsilon-machine has no `a`-transition from a state where `a` has probability zero. -/
theorem epsilonMachine_step_of_prob_eq_zero (κ : Kernel (Past S) (Future S))
    (q : CausalStates S κ) (a : S) (h : (epsilonMachine κ).prob q a = 0) :
    (epsilonMachine κ).step q a = none := by
  simp only [epsilonMachine] at h ⊢
  simp [h]

end MathlibExt.Dynamics.ComputationalMechanics
