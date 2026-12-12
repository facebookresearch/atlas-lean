/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# UC emulation

In Canetti's universally composable security framework a protocol runs beside an **environment**
$E$, which chooses the protocol's inputs, reads its outputs and has an input $z$ of its own, and
an **adversary** $A$, which interacts with the protocol through its backdoor interface.
Protocols, adversaries and environments are families indexed by a security parameter $\kappa$,
and $\mathrm{Exec}(\pi, E, A, \kappa, z)$ is the bit the environment outputs. A protocol $\pi$
**UC-emulates** a protocol $\phi$ when every adversary against $\pi$ can be simulated against
$\phi$ without the environment noticing.

This module carries the model as data rather than building Canetti's machines: an
`ExecutionModel` provides the types of protocols, adversaries, environments, environment inputs
and ideal functionalities, the execution $\mathrm{Exec}$, the step bounds that say when a machine
runs in a given time, the ideal protocol of a functionality, and the dummy adversary. Everything
below is a predicate on such a model, so the definitions can be read against any construction of
the framework.

## Main definitions

* `ExecutionModel`: the data an execution of the framework provides;
* `ExecutionModel.PolytimeAdversary`, `ExecutionModel.PolytimeEnvironment`: a family is
  polynomial-time when, for some constant $c$ and all large $\kappa$, its $\kappa$-th machine is
  $\kappa^c$-time-bounded;
* `ExecutionModel.Indistinguishable`: two executions differ by a negligible amount in $\kappa$,
  uniformly in the environment's input;
* `ExecutionModel.UCEmulates`: the qualitative definition;
* `ExecutionModel.UCEmulatesWith`: the quantitative definition, with simulation overhead and
  emulation slack;
* `ExecutionModel.UCRealizes`: UC emulation of the ideal protocol of a functionality;
* `ExecutionModel.UCEmulatesDummy`: the same with the dummy adversary in place of the universally
  quantified one;
* `ExecutionModel.Composition`: the two ways the framework combines machines, with the execution
  identities they satisfy, which is what the proof of the dummy-adversary claim uses.

## References

* R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school, Boston
  University, 2025, <https://www.bu.edu/riscs/files/2025/08/Canetti.pdf>: the model of protocol
  execution, resource-bounded attacks and polynomial time, protocol emulation in its qualitative
  and quantitative forms, ideal functionalities and UC realization, and the dummy adversary with
  its claim.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.UniversalComposability

open Cslib.Crypto.Framework
open MathlibExt.Probability.TotalVariationDistance

/-- **The data of an execution of the universally composable framework.** Protocols,
adversaries, environments and the environment's input range over the given types; a functionality
has an ideal protocol; `exec` is $\mathrm{Exec}(\pi, E, A, \kappa, z)$, the distribution of the
bit the environment outputs on security parameter $\kappa$ and input $z$; `advTimeBounded A κ t`
and `envTimeBounded E κ t` say that at security parameter $\kappa$ the machine executes at most
$t$ computational steps across all its activations; and `dummyAdversary` is the adversary that
only forwards messages between the environment and the backdoor interface, which is time-bounded
by a fixed polynomial in $\kappa$.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slides "Protocol execution", "The model of protocol execution",
"Resource bounded attacks, polynomial time", "Security specification via Ideal functionalities"
and "Towards proving the UC theorem: The Dummy Adversary". -/
structure ExecutionModel where
  /-- The protocols of the framework. -/
  Protocol : Type*
  /-- The adversaries. -/
  Adversary : Type*
  /-- The environments. -/
  Environment : Type*
  /-- The environment's own input $z$. -/
  Input : Type*
  /-- The ideal functionalities. -/
  Functionality : Type*
  /-- $\mathrm{Exec}(\pi, E, A, \kappa, z)$: the bit the environment outputs. -/
  exec : Protocol → Environment → Adversary → ℕ → Input → PMF Bool
  /-- At security parameter $\kappa$ the adversary runs in at most this many steps. -/
  advTimeBounded : Adversary → ℕ → ℕ → Prop
  /-- At security parameter $\kappa$ the environment runs in at most this many steps. -/
  envTimeBounded : Environment → ℕ → ℕ → Prop
  /-- The ideal protocol $\mathrm{IDEAL}_{\mathcal F}$ of a functionality. -/
  idealProtocol : Functionality → Protocol
  /-- The dummy adversary, which forwards messages in both directions and does nothing else. -/
  dummyAdversary : Adversary
  /-- The exponent of the polynomial that bounds the dummy adversary. -/
  dummyExponent : ℕ
  /-- The dummy adversary is bounded by that polynomial at every security parameter. -/
  dummyAdversary_timeBounded :
    ∀ κ, advTimeBounded dummyAdversary κ (κ ^ dummyExponent)

namespace ExecutionModel

variable (M : ExecutionModel)

/-- **A polynomial-time adversary.** There is a constant $c$ such that for all large enough
$\kappa$ the $\kappa$-th machine of the family is $\kappa^c$-time-bounded.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Resource bounded attacks, polynomial time". -/
def PolytimeAdversary (A : M.Adversary) : Prop :=
  ∃ c K : ℕ, ∀ κ, K ≤ κ → M.advTimeBounded A κ (κ ^ c)

/-- **A polynomial-time environment.** There is a constant $c$ such that for all large enough
$\kappa$ the $\kappa$-th machine of the family is $\kappa^c$-time-bounded.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Resource bounded attacks, polynomial time". -/
def PolytimeEnvironment (E : M.Environment) : Prop :=
  ∃ c K : ℕ, ∀ κ, K ≤ κ → M.envTimeBounded E κ (κ ^ c)

/-- **An adversary that runs in time $t$,** at every security parameter. -/
def AdversaryRunsIn (A : M.Adversary) (t : ℕ) : Prop := ∀ κ, M.advTimeBounded A κ t

/-- **An environment that runs in time $t$,** at every security parameter. -/
def EnvironmentRunsIn (E : M.Environment) (t : ℕ) : Prop := ∀ κ, M.envTimeBounded E κ t

/-- **Indistinguishability of two executions.** The two output bits differ in probability by a
negligible amount in the security parameter, by one bound that serves every input $z$ of the
environment, which is what it means for the ensembles
$\{\mathrm{Exec}(\pi, E, A, \kappa, z)\}_{\kappa, z}$ and
$\{\mathrm{Exec}(\phi, E, S, \kappa, z)\}_{\kappa, z}$ to be indistinguishable as
$\kappa \to \infty$.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Protocol emulation". -/
def Indistinguishable (π φ : M.Protocol) (E : M.Environment) (A S : M.Adversary) : Prop :=
  ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧
    ∀ (κ : ℕ) (z : M.Input),
      |((M.exec π E A κ z) true).toReal - ((M.exec φ E S κ z) true).toReal| ≤ ε κ

/-- **UC emulation.** The protocol $\pi$ UC-emulates the protocol $\phi$ when for every
polynomial-time adversary $A$ there is a polynomial-time adversary $S$ such that for every
polynomial-time environment $E$ the executions of $\pi$ with $A$ and of $\phi$ with $S$ are
indistinguishable. No environment can tell whether it is interacting with $\pi$ and an adversary
of its choice or with $\phi$ and some other adversary; equivalently, any attack on $\pi$ would
have worked on $\phi$, after a translation.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Protocol emulation". -/
def UCEmulates (π φ : M.Protocol) : Prop :=
  ∀ A : M.Adversary, M.PolytimeAdversary A →
    ∃ S : M.Adversary, M.PolytimeAdversary S ∧
      ∀ E : M.Environment, M.PolytimeEnvironment E → M.Indistinguishable π φ E A S

/-- **UC emulation with simulation overhead and emulation slack.** The protocol $\pi$ UC-emulates
$\phi$ with simulation overhead $\delta$ and emulation slack $\varepsilon$ when for every
adversary $A$ running in time $t_A$ there is an adversary $S$ running in time $\delta\, t_A$ such
that for every environment $E$ running in time $t_E$, every security parameter and every input
$z$, the total variation distance between the two executions is less than $\varepsilon(t_E)$.
Unlike the qualitative definition this fixes no asymptotics: the bound depends on the
environment's running time alone.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Protocol emulation: A quantitative formulation". -/
def UCEmulatesWith (π φ : M.Protocol) (δ : ℕ) (ε : ℕ → ℝ) : Prop :=
  ∀ (tA : ℕ) (A : M.Adversary), M.AdversaryRunsIn A tA →
    ∃ S : M.Adversary, M.AdversaryRunsIn S (δ * tA) ∧
      ∀ (tE : ℕ) (E : M.Environment), M.EnvironmentRunsIn E tE →
        ∀ (κ : ℕ) (z : M.Input),
          totalVariationDist (M.exec π E A κ z).toMeasure (M.exec φ E S κ z).toMeasure < ε tE

/-- **UC realization of an ideal functionality.** The protocol $\pi$ UC-realizes the
functionality $\mathcal{F}$ when it UC-emulates the ideal protocol of $\mathcal{F}$.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Realizing an ideal functionality". -/
def UCRealizes (π : M.Protocol) (F : M.Functionality) : Prop :=
  M.UCEmulates π (M.idealProtocol F)

/-- **The dummy-adversary form of UC emulation.** There is a polynomial-time adversary $S$ such
that for every polynomial-time environment the execution of $\pi$ with the dummy adversary and
the execution of $\phi$ with $S$ are indistinguishable. The source's claim is that this is
equivalent to UC emulation: simulating the dummy adversary is enough.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slide "Towards proving the UC theorem: The Dummy Adversary". -/
def UCEmulatesDummy (π φ : M.Protocol) : Prop :=
  ∃ S : M.Adversary, M.PolytimeAdversary S ∧
    ∀ E : M.Environment, M.PolytimeEnvironment E →
      M.Indistinguishable π φ E M.dummyAdversary S

/-- The dummy adversary is polynomial-time. -/
theorem polytimeAdversary_dummyAdversary : M.PolytimeAdversary M.dummyAdversary :=
  ⟨M.dummyExponent, 0, fun κ _ => M.dummyAdversary_timeBounded κ⟩

/-- **UC emulation implies its dummy-adversary form.** This is the direction of the source's
claim that holds in any execution model: the dummy adversary is one of the adversaries the
definition quantifies over. -/
theorem UCEmulates.ucEmulatesDummy {π φ : M.Protocol} (h : M.UCEmulates π φ) :
    M.UCEmulatesDummy π φ :=
  h M.dummyAdversary M.polytimeAdversary_dummyAdversary

/-- **Every protocol UC-emulates itself,** with the identity translation of adversaries. -/
theorem ucEmulates_self (π : M.Protocol) : M.UCEmulates π π := by
  intro A hA
  refine ⟨A, hA, fun E _ => ⟨fun _ => 0, negligibleAdv_zero, fun κ z => ?_⟩⟩
  simp

/-- **The two ways the framework combines machines.** The proof of the dummy-adversary claim
folds an adversary into the environment, and routes one adversary's backdoor interface through
another. `envWithAdversary E A` is the environment that runs $E$ and $A$ together, and
`composeAdversary A S` is the adversary that runs $A$ with its backdoor messages handled by $S$.
Running a protocol with `envWithAdversary E A` and the dummy adversary is running it with $E$ and
$A$, and running it with `composeAdversary A S` is running it with `envWithAdversary E A` and
$S$; both operations keep a polynomial-time machine polynomial-time.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC summer school,
Boston University, 2025, the slides "Towards proving the UC theorem: The Dummy Adversary" and
"Proof of the dummy adversary claim", whose figures are these two identities. -/
structure Composition (M : ExecutionModel) where
  /-- The environment that runs `E` together with the adversary `A`. -/
  envWithAdversary : M.Environment → M.Adversary → M.Environment
  /-- The adversary that runs `A` with its backdoor interface routed through `S`. -/
  composeAdversary : M.Adversary → M.Adversary → M.Adversary
  /-- Folding an adversary into the environment and running the dummy adversary changes no
  execution. -/
  exec_envWithAdversary :
    ∀ ρ E A κ z, M.exec ρ (envWithAdversary E A) M.dummyAdversary κ z = M.exec ρ E A κ z
  /-- Routing `A` through `S` is running `S` against the environment that carries `A`. -/
  exec_composeAdversary :
    ∀ ρ E A S κ z,
      M.exec ρ E (composeAdversary A S) κ z = M.exec ρ (envWithAdversary E A) S κ z
  /-- Folding a polynomial-time adversary into a polynomial-time environment leaves it
  polynomial-time. -/
  polytimeEnvironment_envWithAdversary :
    ∀ E A, M.PolytimeEnvironment E → M.PolytimeAdversary A →
      M.PolytimeEnvironment (envWithAdversary E A)
  /-- Routing one polynomial-time adversary through another leaves it polynomial-time. -/
  polytimeAdversary_composeAdversary :
    ∀ A S, M.PolytimeAdversary A → M.PolytimeAdversary S →
      M.PolytimeAdversary (composeAdversary A S)

end ExecutionModel

end Cslib.Crypto.Framework.UniversalComposability
