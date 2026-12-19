/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

namespace WantedExt.Economics.MechanismSelectionGameWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public structure Primitives where
  typeSpace : Type
  allocationSpace : Type
  typeTopology : TopologicalSpace typeSpace
  allocationTopology : TopologicalSpace allocationSpace
  typeMeasurableSpace : MeasurableSpace typeSpace
  allocationMeasurableSpace : MeasurableSpace allocationSpace
  typePolish : @PolishSpace typeSpace typeTopology
  allocationPolish : @PolishSpace allocationSpace allocationTopology
  typeBorel : @BorelSpace typeSpace typeTopology typeMeasurableSpace
  allocationBorel : @BorelSpace allocationSpace allocationTopology allocationMeasurableSpace
  typeCompact : @CompactSpace typeSpace typeTopology
  typeCountable : Countable typeSpace
  horizon : WithTop ℕ
  outside : allocationSpace

attribute [instance] Primitives.typeTopology Primitives.allocationTopology
  Primitives.typeMeasurableSpace Primitives.allocationMeasurableSpace
  Primitives.typePolish Primitives.allocationPolish Primitives.typeBorel
  Primitives.allocationBorel Primitives.typeCompact Primitives.typeCountable

public abbrev AllocationPath (P : Primitives) :=
  {n : ℕ // (n : WithTop ℕ) < P.horizon} → P.allocationSpace

public structure PayoffsAndFeasibility (P : Primitives) where
  prior : ProbabilityMeasure P.typeSpace
  fullSupport : (prior : Measure P.typeSpace).support = Set.univ
  principalPayoff : P.typeSpace × AllocationPath P → ℝ
  agentPayoff : P.typeSpace × AllocationPath P → ℝ
  principalMeasurable : Measurable principalPayoff
  agentMeasurable : Measurable agentPayoff
  bounded : ∃ B : ℝ, ∀ x, |principalPayoff x| ≤ B ∧ |agentPayoff x| ≤ B
  feasible : List P.allocationSpace → Set P.allocationSpace
  feasibleMeasurable : ∀ h, MeasurableSet (feasible h)
  outsideFeasible : ∀ h, P.outside ∈ feasible h

public structure ProbabilityStructures (P : Primitives) where
  borel : BorelSpace (ProbabilityMeasure P.typeSpace)
  polish : PolishSpace (ProbabilityMeasure P.typeSpace)

public theorem canonicalInputBorel (P : Primitives) : BorelSpace P.typeSpace :=
  P.typeBorel

public theorem canonicalOutputBorel (P : Primitives) (B : ProbabilityStructures P) :
    BorelSpace (ProbabilityMeasure P.typeSpace) := B.borel

public instance optionMeasurable (X : Type*) [MeasurableSpace X] :
    MeasurableSpace (Option X) :=
  MeasurableSpace.comap (fun x => match x with
    | none => Sum.inl ()
    | some a => Sum.inr a) (inferInstance : MeasurableSpace (Unit ⊕ X))

public instance optionTopology (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (Option X) :=
  TopologicalSpace.induced (fun x => match x with
    | none => Sum.inl ()
    | some a => Sum.inr a) (inferInstance : TopologicalSpace (Unit ⊕ X))

public structure MessageFamily (P : Primitives) where
  index : Type
  input : index → Type
  output : index → Type
  inputTopology : ∀ i, TopologicalSpace (input i)
  outputTopology : ∀ i, TopologicalSpace (output i)
  inputMeasurableSpace : ∀ i, MeasurableSpace (input i)
  outputMeasurableSpace : ∀ i, MeasurableSpace (output i)
  inputBorel : ∀ i, @BorelSpace (input i) (inputTopology i) (inputMeasurableSpace i)
  outputBorel : ∀ i, @BorelSpace (output i) (outputTopology i) (outputMeasurableSpace i)

attribute [instance] MessageFamily.inputTopology MessageFamily.outputTopology
  MessageFamily.inputMeasurableSpace MessageFamily.outputMeasurableSpace
  MessageFamily.inputBorel MessageFamily.outputBorel

public def Admissible {P : Primitives} (C : MessageFamily P) : Prop :=
  (∀ i, PolishSpace (C.input i) ∧ PolishSpace (C.output i) ∧
    BorelSpace (C.input i) ∧ BorelSpace (C.output i) ∧ Countable (C.input i) ∧
    Nonempty (P.typeSpace ↪ C.input i) ∧
    Nonempty (ProbabilityMeasure P.typeSpace ↪ C.output i)) ∧
  ∃ i, C.input i = P.typeSpace ∧ C.output i = ProbabilityMeasure P.typeSpace ∧
    HEq (C.inputTopology i) P.typeTopology ∧
    HEq (C.inputMeasurableSpace i) P.typeMeasurableSpace ∧
    HEq (C.outputTopology i) (inferInstance : TopologicalSpace (ProbabilityMeasure P.typeSpace)) ∧
    HEq (C.outputMeasurableSpace i)
      (inferInstance : MeasurableSpace (ProbabilityMeasure P.typeSpace))

public noncomputable def canonicalFamily (P : Primitives) (B : ProbabilityStructures P) :
    MessageFamily P where
  index := Unit
  input := fun _ => P.typeSpace
  output := fun _ => ProbabilityMeasure P.typeSpace
  inputTopology := fun _ => inferInstance
  outputTopology := fun _ => inferInstance
  inputMeasurableSpace := fun _ => inferInstance
  outputMeasurableSpace := fun _ => inferInstance
  inputBorel := fun _ => canonicalInputBorel P
  outputBorel := fun _ => canonicalOutputBorel P B

public abbrev Mechanism {P : Primitives} (C : MessageFamily P) (i : C.index) :=
  {φ : C.input i → ProbabilityMeasure (C.output i × P.allocationSpace) // Measurable φ}

public abbrev Offer {P : Primitives} (C : MessageFamily P) := Σ i, Mechanism C i
public abbrev Input {P : Primitives} (C : MessageFamily P) := Σ i, C.input i
public abbrev Output {P : Primitives} (C : MessageFamily P) := Σ i, C.output i
public abbrev Event {P : Primitives} (C : MessageFamily P) :=
  ℝ × Offer C × Bool × Option (Output C) × P.allocationSpace
public abbrev History {P : Primitives} (C : MessageFamily P) := List (Event C)
public abbrev HiddenHistory {P : Primitives} (C : MessageFamily P) :=
  P.typeSpace × List (Option (Input C))
public abbrev PrivateHistory {P : Primitives} (C : MessageFamily P) :=
  History C × HiddenHistory C
public abbrev Play {P : Primitives} (C : MessageFamily P) :=
  P.typeSpace × (ℕ → Event C) × (ℕ → Option (Input C))

public noncomputable instance historyMeasurable {P : Primitives} (C : MessageFamily P) :
    MeasurableSpace (History C) := borel _
public instance inputHistoryMeasurable {P : Primitives} (C : MessageFamily P) :
    MeasurableSpace (List (Option (Input C))) := borel _

public def eventAllocation {P : Primitives} {C : MessageFamily P} (e : Event C) :
    P.allocationSpace := e.2.2.2.2
public def eventOffer {P : Primitives} {C : MessageFamily P} (e : Event C) : Offer C := e.2.1
public def eventParticipation {P : Primitives} {C : MessageFamily P} (e : Event C) : Bool :=
  e.2.2.1
public def eventOutput {P : Primitives} {C : MessageFamily P} (e : Event C) :
    Option (Output C) := e.2.2.2.1

public def FeasibleOffer {P : Primitives} {C : MessageFamily P}
    (D : PayoffsAndFeasibility P) (h : History C) (k : Offer C) : Prop :=
  ∀ m, (k.2.val m : Measure (C.output k.1 × P.allocationSpace))
    (Set.univ ×ˢ D.feasible (h.map eventAllocation)) = 1

public def ValidHistory {P : Primitives} {C : MessageFamily P}
    (D : PayoffsAndFeasibility P) (h : History C) : Prop :=
  ∀ n e, h[n]? = some e → e.1 ∈ Set.Icc 0 1 ∧
    FeasibleOffer D (h.take n) (eventOffer e) ∧
    eventAllocation e ∈ D.feasible ((h.take n).map eventAllocation) ∧
    (if eventParticipation e then
      ∃ s, eventOutput e = some ⟨(eventOffer e).1, s⟩
    else eventOutput e = none ∧ eventAllocation e = P.outside)

public def ValidPrivateHistory {P : Primitives} {C : MessageFamily P}
    (D : PayoffsAndFeasibility P) (h : PrivateHistory C) : Prop :=
  ValidHistory D h.1 ∧ h.2.2.length = h.1.length ∧
    ∀ (n : ℕ) (e : Event C) (m : Option (Input C)), h.1[n]? = some e → h.2.2[n]? = some m →
      if eventParticipation e then
        ∃ x : C.input (eventOffer e).1, m = some (Sigma.mk (eventOffer e).1 x)
      else m = none

public def appendHistory {P : Primitives} {C : MessageFamily P}
    (h : PrivateHistory C) (e : Event C) (m : Option (Input C)) : PrivateHistory C :=
  (h.1 ++ [e], h.2.1, h.2.2 ++ [m])

public def playPrefix {P : Primitives} {C : MessageFamily P} (x : Play C) (n : ℕ) :
    PrivateHistory C :=
  (List.ofFn (fun j : Fin n => x.2.1 j), x.1, List.ofFn (fun j : Fin n => x.2.2 j))

public def outcome {P : Primitives} {C : MessageFamily P} (x : Play C) :
    P.typeSpace × AllocationPath P :=
  (x.1, fun n => eventAllocation (x.2.1 n.val))

public structure Profile {P : Primitives} (C : MessageFamily P)
    (D : PayoffsAndFeasibility P) where
  principal : Kernel (History C × ℝ) (Offer C)
  participate : ∀ i, Kernel (PrivateHistory C × ℝ × Mechanism C i) Bool
  report : ∀ i, Kernel (PrivateHistory C × ℝ × Mechanism C i) (C.input i)
  principalMarkov : IsMarkovKernel principal
  participateMarkov : ∀ i, IsMarkovKernel (participate i)
  reportMarkov : ∀ i, IsMarkovKernel (report i)
  feasibleOffers : ∀ h ω, ValidHistory D h → (h.length : WithTop ℕ) < P.horizon →
    ω ∈ Set.Icc 0 1 → principal (h, ω) {k | FeasibleOffer D h k} = 1

public noncomputable def uniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

public noncomputable def acceptanceIntegral {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (p : Profile C D) (h : PrivateHistory C) (ω : ℝ)
    (k : Offer C) (f : PrivateHistory C → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ m, ∫⁻ sa,
    f (appendHistory h (ω, k, true, some ⟨k.1, sa.1⟩, sa.2) (some ⟨k.1, m⟩))
      ∂(k.2.val m : Measure (C.output k.1 × P.allocationSpace))
    ∂p.report k.1 (h, ω, k.2)

public noncomputable def periodIntegral {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (p : Profile C D) (h : PrivateHistory C) (ω : ℝ)
    (k : Offer C) (f : PrivateHistory C → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ b, (if b then acceptanceIntegral p h ω k f
    else f (appendHistory h (ω, k, false, none, P.outside) none))
    ∂p.participate k.1 (h, ω, k.2)

public structure Continuation {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (p : Profile C D) where
  beforeOffer : PrivateHistory C × ℝ → ProbabilityMeasure (Play C)
  afterOffer : PrivateHistory C × ℝ × Offer C → ProbabilityMeasure (Play C)
  afterParticipation : PrivateHistory C × ℝ × Offer C → ProbabilityMeasure (Play C)
  beforeMeasurable : Measurable beforeOffer
  offerMeasurable : Measurable afterOffer
  participationMeasurable : Measurable afterParticipation
  prefixLaw : ∀ h ω, ValidPrivateHistory D h → (beforeOffer (h, ω) : Measure (Play C))
    {x | playPrefix x h.1.length = h} = 1
  offerPrefix : ∀ h ω k, ValidPrivateHistory D h → (afterOffer (h, ω, k) : Measure (Play C))
    {x | playPrefix x h.1.length = h} = 1
  participationPrefix : ∀ h ω k, ValidPrivateHistory D h →
    (afterParticipation (h, ω, k) : Measure (Play C))
    {x | playPrefix x h.1.length = h} = 1
  offerLaw : ∀ h ω B, ValidPrivateHistory D h →
    (h.1.length : WithTop ℕ) < P.horizon → ω ∈ Set.Icc 0 1 → MeasurableSet B →
    (beforeOffer (h, ω) : Measure (Play C)) B =
      ∫⁻ k, (afterOffer (h, ω, k) : Measure (Play C)) B ∂p.principal (h.1, ω)
  participationLaw : ∀ h ω k B, ValidPrivateHistory D h →
    (h.1.length : WithTop ℕ) < P.horizon → ω ∈ Set.Icc 0 1 →
    FeasibleOffer D h.1 k → MeasurableSet B →
    (afterOffer (h, ω, k) : Measure (Play C)) B =
      ∫⁻ b, (if b then (afterParticipation (h, ω, k) : Measure (Play C)) B
        else ∫⁻ ω',
          (beforeOffer (appendHistory h (ω, k, false, none, P.outside) none, ω') :
            Measure (Play C)) B ∂uniform) ∂p.participate k.1 (h, ω, k.2)
  reportingLaw : ∀ h ω k B, ValidPrivateHistory D h →
    (h.1.length : WithTop ℕ) < P.horizon → ω ∈ Set.Icc 0 1 →
    FeasibleOffer D h.1 k → MeasurableSet B →
    (afterParticipation (h, ω, k) : Measure (Play C)) B =
      acceptanceIntegral p h ω k (fun h' =>
        ∫⁻ ω', (beforeOffer (h', ω') : Measure (Play C)) B ∂uniform)

public structure Game {P : Primitives} (C : MessageFamily P)
    (D : PayoffsAndFeasibility P) where
  continuation : ∀ p : Profile C D, Continuation p

public structure Assessment {P : Primitives} (C : MessageFamily P)
    (D : PayoffsAndFeasibility P) where
  profile : Profile C D
  belief : Kernel (History C) (HiddenHistory C)
  beliefMarkov : IsMarkovKernel belief
  beliefHistories : ∀ h, ValidHistory D h → belief h {z | ValidPrivateHistory D (h, z)} = 1

public noncomputable def principalValue {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (G : Game C D) (a : Assessment C D)
    (p : Profile C D) (h : History C) (ω : ℝ) : ℝ :=
  ∫ z, (∫ x, D.principalPayoff (outcome x)
    ∂((G.continuation p).beforeOffer ((h, z), ω) : Measure (Play C))) ∂a.belief h

public noncomputable def agentValue {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (G : Game C D) (p : Profile C D)
    (h : PrivateHistory C) (ω : ℝ) (k : Offer C) : ℝ :=
  ∫ x, D.agentPayoff (outcome x)
    ∂((G.continuation p).afterOffer (h, ω, k) : Measure (Play C))

public noncomputable def reportingValue {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (G : Game C D) (p : Profile C D)
    (h : PrivateHistory C) (ω : ℝ) (k : Offer C) : ℝ :=
  ∫ x, D.agentPayoff (outcome x)
    ∂((G.continuation p).afterParticipation (h, ω, k) : Measure (Play C))

public def SequentiallyRational {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (G : Game C D) (a : Assessment C D) : Prop :=
  (∀ h ω, ValidHistory D h → (h.length : WithTop ℕ) < P.horizon →
    ω ∈ Set.Icc 0 1 → ∀ p : Profile C D,
      p.participate = a.profile.participate → p.report = a.profile.report →
      principalValue G a p h ω ≤ principalValue G a a.profile h ω) ∧
  (∀ h ω k, ValidPrivateHistory D h → (h.1.length : WithTop ℕ) < P.horizon →
    ω ∈ Set.Icc 0 1 → FeasibleOffer D h.1 k → ∀ p : Profile C D,
      p.principal = a.profile.principal →
      agentValue G p h ω k ≤ agentValue G a.profile h ω k ∧
      reportingValue G p h ω k ≤ reportingValue G a.profile h ω k)

public def BayesConsistent {P : Primitives} {C : MessageFamily P}
    {D : PayoffsAndFeasibility P} (a : Assessment C D) : Prop :=
  (a.belief [] ).map Prod.fst = (D.prior : Measure P.typeSpace) ∧
  ∀ h ω k E B, ValidHistory D h → (h.length : WithTop ℕ) < P.horizon →
    ω ∈ Set.Icc 0 1 → FeasibleOffer D h k → MeasurableSet E → MeasurableSet B →
    (∫⁻ z, periodIntegral a.profile (h, z) ω k
      (fun h' => E.indicator (fun _ => B.indicator (fun _ => 1) h'.2) h'.1) ∂a.belief h) =
    ∫⁻ z, periodIntegral a.profile (h, z) ω k
      (fun h' => E.indicator (fun _ => a.belief h'.1 B) h'.1) ∂a.belief h

public def PBE {P : Primitives} {C : MessageFamily P} {D : PayoffsAndFeasibility P}
    (G : Game C D) (a : Assessment C D) : Prop :=
  SequentiallyRational G a ∧ BayesConsistent a

public def Induces {P : Primitives} {C : MessageFamily P} {D : PayoffsAndFeasibility P}
    (G : Game C D) (p : Profile C D) (η : ProbabilityMeasure (P.typeSpace × AllocationPath P)) :
    Prop :=
  ∀ B, MeasurableSet B → (η : Measure (P.typeSpace × AllocationPath P)) B =
    ∫⁻ θ, (∫⁻ ω,
      ((G.continuation p).beforeOffer (([], θ, []), ω) : Measure (Play C))
        (outcome ⁻¹' B) ∂uniform) ∂(D.prior : Measure P.typeSpace)

public def pbeOutcomes {P : Primitives} {C : MessageFamily P} {D : PayoffsAndFeasibility P}
    (G : Game C D) : Set (ProbabilityMeasure (P.typeSpace × AllocationPath P)) :=
  {η | ∃ a : Assessment C D, PBE G a ∧ Induces G a.profile η}

public def CanonicalMechanism (P : Primitives) (B : ProbabilityStructures P)
    (k : Offer (canonicalFamily P B)) : Prop :=
  ∃ β : P.typeSpace → ProbabilityMeasure (ProbabilityMeasure P.typeSpace),
    ∃ α : ProbabilityMeasure P.typeSpace → ProbabilityMeasure P.allocationSpace,
      Measurable β ∧ Measurable α ∧
      ∀ θ V B, MeasurableSet V → MeasurableSet B →
        (k.2.val θ).toMeasure (V ×ˢ B) = ∫⁻ μ in V, (α μ : Measure P.allocationSpace) B
          ∂(β θ : Measure (ProbabilityMeasure P.typeSpace))

public def CanonicalAssessment {P : Primitives} {B : ProbabilityStructures P}
    {D : PayoffsAndFeasibility P}
    (a : Assessment (canonicalFamily P B) D) : Prop :=
  (∀ h ω, ValidHistory D h → (h.length : WithTop ℕ) < P.horizon →
    ω ∈ Set.Icc 0 1 → ∃ S : Set (Offer (canonicalFamily P B)),
      MeasurableSet S ∧ S ⊆ {k | CanonicalMechanism P B k} ∧
        a.profile.principal (h, ω) S = 1) ∧
  (∀ h ω, ValidHistory D h → (h.length : WithTop ℕ) < P.horizon →
    ω ∈ Set.Icc 0 1 → ∀ k ∈ (a.profile.principal (h, ω)).support,
      FeasibleOffer D h k →
      (∀ θ r, ValidPrivateHistory D (h, θ, r) →
        θ ∈ ((a.belief h).map Prod.fst).support →
        a.profile.participate k.1 ((h, θ, r), ω, k.2) {true} = 1) ∧
      (∀ θ r, ValidPrivateHistory D (h, θ, r) →
        a.profile.report k.1 ((h, θ, r), ω, k.2) = Measure.dirac θ) ∧
      (∀ (μ : ProbabilityMeasure P.typeSpace) (x : P.allocationSpace),
        ValidHistory D (h ++ [(ω, k, true, some ⟨k.1, μ⟩, x)]) →
        (a.belief (h ++ [(ω, k, true, some ⟨k.1, μ⟩, x)])).map Prod.fst =
          (μ : Measure P.typeSpace))) ∧
  (∀ h θ r r' ω k, ValidPrivateHistory D (h, θ, r) →
    ValidPrivateHistory D (h, θ, r') →
    (h.length : WithTop ℕ) < P.horizon → ω ∈ Set.Icc 0 1 → FeasibleOffer D h k →
    a.profile.participate k.1 ((h, θ, r), ω, k.2) =
      a.profile.participate k.1 ((h, θ, r'), ω, k.2) ∧
    a.profile.report k.1 ((h, θ, r), ω, k.2) =
      a.profile.report k.1 ((h, θ, r'), ω, k.2))

public def canonicalOutcomes {P : Primitives} {B : ProbabilityStructures P}
    {D : PayoffsAndFeasibility P}
    (G : Game (canonicalFamily P B) D) :
    Set (ProbabilityMeasure (P.typeSpace × AllocationPath P)) :=
  {η | ∃ a : Assessment (canonicalFamily P B) D,
    PBE G a ∧ CanonicalAssessment a ∧ Induces G a.profile η}

public structure GamePair {P : Primitives} (B : ProbabilityStructures P) (C : MessageFamily P)
    (D : PayoffsAndFeasibility P) where
  selectionGame : Game C D
  canonicalGame : Game (canonicalFamily P B) D
  selectionPBEOutcomes : Set (ProbabilityMeasure (P.typeSpace × AllocationPath P))
  canonicalPBEOutcomes : Set (ProbabilityMeasure (P.typeSpace × AllocationPath P))
  canonicalAssessmentOutcomes : Set (ProbabilityMeasure (P.typeSpace × AllocationPath P))

/-- The mechanism-selection game and the canonical game over a finite or infinite horizon.
Types are at most countable, compact Polish with a full-support prior; allocations are Polish,
payoffs bounded measurable, and each measurable feasible set contains the outside option.
The admissible family contains the type/belief message pair and satisfies the stated cardinal
bounds. A period consists of independent public uniform randomization, a feasible mechanism offer,
participation, private reporting, and public output/allocation; refusal implements the outside
option. Finite public histories record these events, and private histories add type and inputs.
The game carries measurable continuation distributions with the prescribed transition laws.
An assessment has measurable behavioral strategies and beliefs on type/input histories. PBE
requires continuation-payoff optimality at every decision and local Bayes disintegration wherever
updating is possible, with null observations unrestricted. Its outcomes are the induced laws on
type/allocation paths. The canonical game uses only the type/belief message pair. Canonical offers
factor as β followed by α on every measurable rectangle. At each valid active public history and
public randomization, canonical assessments assign probability one to a measurable set of
canonical offers. Separately, every feasible offer in the principal strategy's topological support
satisfies conditions 2(a)–(c): participation by belief-support types, truthful reports by every
type, and posterior type marginal equal to the output belief. Agent behavior depends only on type
and public history. The three outcome
sets are respectively all selection-game PBE outcomes, all canonical-game PBE outcomes, and
canonical-game outcomes of canonical PBE assessments.

The belief-message space explicitly carries its Polish and Borel structures for the weak
topology and evaluation σ-algebra. Periods are indexed from zero; a horizon T uses indices n < T.
Finite histories are Borel lists;
infinite plays are sequences, with irrelevant tails after a finite horizon. Beliefs omit the
current independent public coin. Bayes updating is written as a local disintegration identity,
and sequential rationality compares all measurable continuation deviations at the offer,
participation and reporting decisions. Principal strategies assign probability one to feasible
offers. Canonicality requires a measurable full-mass subset of canonical offers, without assuming
the canonical set is measurable or closed. Conditions 2(a)–(c) apply to feasible offers in the
principal strategy's topological support.

Source: L. Doval and V. Skreta, “Mechanism design with limited commitment”, Econometrica 90(4)
(2022), 1463–1500, https://doi.org/10.3982/ECTA16846; final accepted manuscript of December 10,
2021, https://par.nsf.gov/biblio/10483160, Section 2, Definitions 1–2, and Appendix A,
Definitions A.1–A.3. -/
def_wanted mechanism_selection_game_and_canonical_game (P : Primitives)
    (B : ProbabilityStructures P) (D : PayoffsAndFeasibility P) (C : MessageFamily P)
    (hC : Admissible C) :
    {G : GamePair B C D //
      G.selectionPBEOutcomes = pbeOutcomes G.selectionGame ∧
      G.canonicalPBEOutcomes = pbeOutcomes G.canonicalGame ∧
      G.canonicalAssessmentOutcomes = canonicalOutcomes G.canonicalGame}

end WantedExt.Economics.MechanismSelectionGameWanted
