/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace MathlibExt.Dynamics.EpsilonMachineWanted

/-!
# Causal states and the epsilon-machine of a stationary finite-alphabet process

`epsilon_machine`: for a stationary process over a nonempty finite alphabet, equipped with a
Markov predictive kernel giving the future-given-past conditional distribution and compatible
with past extension, causal equivalence of pasts (equal predictive distributions), the causal
states as its classes, and the unifilar symbol-labeled epsilon-machine on those states.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Past (S : Type*) := {i : ℤ // i < 0} → S

abbrev Future (S : Type*) := {i : ℤ // 0 ≤ i} → S

def PredictiveConsistent (S : Type*) [MeasurableSpace S] (μ : Measure (ℤ → S))
    (κ : Kernel (Past S) (Future S)) : Prop :=
  let split : (ℤ → S) → Past S × Future S :=
    fun x => (fun i => x i.val, fun j => x j.val)
  let joint := μ.map split
  ∀ (A : Set (Past S)) (B : Set (Future S)), MeasurableSet A → MeasurableSet B →
    joint (Set.prod A B) = ∫⁻ p in A, κ p B ∂joint.fst

def causalSetoid (S : Type*) [MeasurableSpace S]
    (κ : Kernel (Past S) (Future S)) : Setoid (Past S) where
  r := fun p p' => κ p = κ p'
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

abbrev CausalStates (S : Type*) [MeasurableSpace S]
    (κ : Kernel (Past S) (Future S)) :=
  Quotient (causalSetoid S κ)

def extendPast (S : Type*) (p : Past S) (a : S) : Past S :=
  fun i => if h : (i.val + 1) < 0 then p ⟨i.val + 1, h⟩ else a

def shiftFuture (S : Type*) (f : Future S) : Future S :=
  fun j => f ⟨j.val + 1, by have h := j.property; omega⟩

def PredictiveCompatible (S : Type*) [MeasurableSpace S]
    (κ : Kernel (Past S) (Future S)) : Prop :=
  ∀ (p : Past S) (a : S) (B : Set (Future S)), MeasurableSet B →
    (κ p) {f | f ⟨0, le_refl 0⟩ = a} ≠ 0 →
    (κ (extendPast S p a)) B * (κ p) {f | f ⟨0, le_refl 0⟩ = a}
      = (κ p) ((shiftFuture S ⁻¹' B) ∩ {f | f ⟨0, le_refl 0⟩ = a})

structure EpsilonMachine (S State : Type*) where
  step : State → S → Option State
  prob : State → S → ℝ≥0∞

/-- **Epsilon-machine of a stationary finite-alphabet process.** Let $(S_t)_{t \in \mathbb{Z}}$ be a
stationary process over a nonempty finite alphabet $S$: a probability measure $\mu$ on
$\mathbb{Z} \to S$ invariant under the two-sided shift. Let $\kappa$ be a Markov kernel from
pasts $\{i < 0\} \to S$ to futures $\{i \ge 0\} \to S$ consistent with $\mu$, i.e. a version of
the future-given-past conditional distribution, and compatible with past extension: whenever
$\kappa_p\{f : f_0 = a\} \ne 0$, $\kappa_{p \cdot a}$ is $\kappa_p$ conditioned on
$\{f : f_0 = a\}$ and pushed forward by the left shift on futures. Two pasts $p, p'$ are
*causally equivalent* when $\kappa_p = \kappa_{p'}$, and the *causal states* are the equivalence
classes. The $\varepsilon$-machine is the unifilar machine on causal states with, for each past $p$
and symbol $a$, transition probability $\mathrm{prob}([p], a) = \kappa_p\{f : f_0 = a\}$;
deterministic transition $[p] \xrightarrow{a} [p \cdot a]$ following past extension by $a$
wherever $\mathrm{prob}([p], a) \ne 0$; and no transition where it equals $0$.

Source: C. R. Shalizi and J. P. Crutchfield, "Computational mechanics: Pattern and prediction,
structure and simplicity", _Journal of Statistical Physics_ 104 (2001), no. 3–4, 817–879
(https://doi.org/10.1023/A:1010388907793), Definitions 5, 8, 9, and 12 and Lemma 5. The
predictive kernel is a surrogate for the induced conditional distribution on admissible pasts;
extension compatibility is supplied as part of the surrogate (the source's induced laws satisfy
the positive-probability update identity pointwise, while an arbitrary almost-everywhere version
need not), and nonemptiness of the alphabet and discrete measurability are supplied following the
source. -/
public def_wanted epsilon_machine {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Nonempty S]
    (μ : Measure (ℤ → S)) [IsProbabilityMeasure μ]
    (hstat : MeasurePreserving
      (SymbolicDynamics.FullShift.shift (1 : ℤ) : (ℤ → S) → (ℤ → S)) μ μ)
    (κ : Kernel (Past S) (Future S)) (hmarkov : IsMarkovKernel κ)
    (hcons : PredictiveConsistent S μ κ) (hcompat : PredictiveCompatible S κ) :
    {M : EpsilonMachine S (CausalStates S κ) //
      (∀ (p : Past S) (a : S),
        M.prob (Quotient.mk _ p) a = (κ p) {f | f ⟨0, le_refl 0⟩ = a}) ∧
      (∀ (p : Past S) (a : S), M.prob (Quotient.mk _ p) a ≠ 0 →
        M.step (Quotient.mk _ p) a = some (Quotient.mk _ (extendPast S p a))) ∧
      (∀ (p : Past S) (a : S), M.prob (Quotient.mk _ p) a = 0 →
        M.step (Quotient.mk _ p) a = none)}

end MathlibExt.Dynamics.EpsilonMachineWanted
