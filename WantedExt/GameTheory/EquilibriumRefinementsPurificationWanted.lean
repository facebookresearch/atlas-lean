/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Equilibrium refinements and purification

Statements of Selten's perfect equilibrium theorem, the Kreps–Wilson sequential equilibrium
theorem, the Kohlberg–Mertens structure theorem and Harsanyi's purification theorem.
-/

@[expose] public section

namespace WantedExt.GameTheory.EquilibriumRefinementsPurificationWanted

/-- The finite probability simplex `{x : α → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

open MeasureTheory

/-- A finite extensive game: histories hist (reversed action lists, prefix closed, containing
the root []), owner h = some i at decision nodes of i and none at chance nodes, information sets
info h (equal sets have equal owners and equal available actions {a | a :: h ∈ hist}), chance
probabilities positive on available moves and summing to one, and payoffs payoff i z.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
structure FiniteExtensiveGame (ι I A : Type*) [Fintype A] [DecidableEq A] where
  /-- the finite prefix-closed set of histories -/
  hist : Finset (List A)
  nil_mem : [] ∈ hist
  tail_mem : ∀ a h, a :: h ∈ hist → h ∈ hist
  /-- the player moving at a decision node, none at chance nodes -/
  owner : List A → Option ι
  /-- the information set of a decision node -/
  info : List A → I
  /-- chance move probabilities -/
  chanceProb : List A → A → ℝ
  /-- terminal payoffs -/
  payoff : ι → List A → ℝ
  info_consistent : ∀ h ∈ hist, ∀ h' ∈ hist, (∃ a, a :: h ∈ hist) → (∃ a, a :: h' ∈ hist) →
    (owner h).isSome → (owner h').isSome → info h = info h' →
    owner h = owner h' ∧ ∀ a, a :: h ∈ hist ↔ a :: h' ∈ hist
  chance_pos : ∀ h ∈ hist, owner h = none → ∀ a, a :: h ∈ hist → 0 < chanceProb h a
  chance_zero : ∀ h ∈ hist, owner h = none → ∀ a, a :: h ∉ hist → chanceProb h a = 0
  chance_sum : ∀ h ∈ hist, owner h = none → (∃ a, a :: h ∈ hist) → ∑ a, chanceProb h a = 1

variable {ι I A : Type*} [Fintype A] [DecidableEq A]

/-- h is a decision node of player i: h ∈ hist, h has a successor and owner h = some i.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def IsDecision (G : FiniteExtensiveGame ι I A) (h : List A) (i : ι) : Prop :=
  h ∈ G.hist ∧ (∃ a, a :: h ∈ G.hist) ∧ G.owner h = some i

/-- The available actions {a | a :: h ∈ hist} at h. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
def availActions (G : FiniteExtensiveGame ι I A) (h : List A) : Finset A :=
  Finset.univ.filter fun a => a :: h ∈ G.hist

open Classical in
/-- The terminal histories {z ∈ hist | no a :: z ∈ hist}. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
noncomputable def terminals (G : FiniteExtensiveGame ι I A) : Finset (List A) :=
  G.hist.filter fun z => ∀ a, a :: z ∉ G.hist

/-- The probability of move a at h: chanceProb h a at chance nodes, b (info h) a otherwise.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def moveProb (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (h : List A) (a : A) : ℝ :=
  match G.owner h with
  | none => G.chanceProb h a
  | some _ => b (G.info h) a

/-- condProb b x z = P_b(z | x), the product of move probabilities from x to z (zero unless x
is an ancestor of z: x.IsSuffix z for reversed action lists); P_b(z) = condProb b [] z.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def condProb (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (x : List A) : List A → ℝ
  | [] => if x = [] then 1 else 0
  | a :: z => if a :: z = x then 1 else condProb G b x z * moveProb G b z a

/-- The continuation payoff ∑ z terminal, P_b(z | x) payoff i z. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
noncomputable def contPayoff (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (x : List A)
    (i : ι) : ℝ :=
  ∑ z ∈ terminals G, condProb G b x z * G.payoff i z

/-- A behavior strategy profile: at every decision node h, b (info h) is a probability vector
supported on the available actions. Selten (1975), https://doi.org/10.1007/bf01766400 -/
def IsBehaviorProfile (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  ∀ h i, IsDecision G h i → (∀ a, 0 ≤ b (G.info h) a) ∧
    (∀ a ∉ availActions G h, b (G.info h) a = 0) ∧ ∑ a, b (G.info h) a = 1

open Classical in
/-- The profile that follows b' at the information sets of player i and b elsewhere.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
noncomputable def deviate (G : FiniteExtensiveGame ι I A) (i : ι) (b b' : I → A → ℝ) :
    I → A → ℝ :=
  fun J => if ∃ h, IsDecision G h i ∧ G.info h = J then b' J else b J

/-- Nash equilibrium: no player i gains from any behavior strategy deviation,
contPayoff (deviate i b b') [] i ≤ contPayoff b [] i. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
def IsNash (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ ∀ i b', IsBehaviorProfile G b' →
    contPayoff G (deviate G i b b') [] i ≤ contPayoff G b [] i

/-- x roots a subgame: x ∈ hist, if x is a decision node its information set is {x} (chance
and terminal nodes are singletons), and every information set of decision nodes lies inside the
successors of x (histories with suffix x, x included) or is disjoint from them. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
def IsSubgameRoot (G : FiniteExtensiveGame ι I A) (x : List A) : Prop :=
  x ∈ G.hist ∧ (∀ h i j, IsDecision G h i → IsDecision G x j → G.info h = G.info x → h = x) ∧
    ∀ h h' i j, IsDecision G h i → IsDecision G h' j → G.info h = G.info h' →
      (x.IsSuffix h ↔ x.IsSuffix h')

/-- Subgame perfect equilibrium: b induces a Nash equilibrium in every subgame. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
def IsSubgamePerfect (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ ∀ x, IsSubgameRoot G x → ∀ i b', IsBehaviorProfile G b' →
    contPayoff G (deviate G i b b') x i ≤ contPayoff G b x i

/-- The experience of player i along h: the list of pairs (info h₀, a) for the moves a of i at
nodes h₀ on the path to h. Selten (1975), https://doi.org/10.1007/bf01766400 -/
def experience [DecidableEq ι] (G : FiniteExtensiveGame ι I A) (i : ι) : List A → List (I × A)
  | [] => []
  | a :: h => (if G.owner h = some i then [(G.info h, a)] else []) ++ experience G i h

/-- Perfect recall: two decision nodes of i in one information set have equal experience.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def HasPerfectRecall [DecidableEq ι] (G : FiniteExtensiveGame ι I A) : Prop :=
  ∀ h h' i, IsDecision G h i → IsDecision G h' i → G.info h = G.info h' →
    experience G i h = experience G i h'

/-- A perturbation: η (info h) a > 0 on available actions and ∑ a ∈ A(h), η (info h) a < 1.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def IsPerturbation (G : FiniteExtensiveGame ι I A) (η : I → A → ℝ) : Prop :=
  ∀ h i, IsDecision G h i → (∀ a ∈ availActions G h, 0 < η (G.info h) a) ∧
    ∑ a ∈ availActions G h, η (G.info h) a < 1

/-- Equilibrium of the perturbed game (G, η): b is admissible (b ≥ η on available actions) and
no admissible change c of b (info h) alone raises the payoff of the player moving at h.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def IsPerturbedEquilibrium [DecidableEq I] (G : FiniteExtensiveGame ι I A)
    (η b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧
    (∀ h i, IsDecision G h i → ∀ a ∈ availActions G h, η (G.info h) a ≤ b (G.info h) a) ∧
    ∀ h i, IsDecision G h i → ∀ c : A → ℝ, (∀ a ∈ availActions G h, η (G.info h) a ≤ c a) →
      (∀ a ∉ availActions G h, c a = 0) → ∑ a, c a = 1 →
        contPayoff G (Function.update b (G.info h) c) [] i ≤ contPayoff G b [] i

/-- Completely mixed: b (info h) a > 0 for every available action at every decision node.
Selten (1975), https://doi.org/10.1007/bf01766400 -/
def IsCompletelyMixed (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) : Prop :=
  ∀ h i, IsDecision G h i → ∀ a ∈ availActions G h, 0 < b (G.info h) a

/-- Perfect equilibrium: b is the limit of equilibria b k of perturbed games (G, η k) with
η k → 0. Selten (1975), https://doi.org/10.1007/bf01766400 -/
def IsPerfectEquilibrium [DecidableEq I] (G : FiniteExtensiveGame ι I A)
    (b : I → A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ ∃ η bk : ℕ → I → A → ℝ, (∀ k, IsPerturbation G (η k)) ∧
    (∀ J a, Filter.Tendsto (fun k => η k J a) Filter.atTop (nhds 0)) ∧
    (∀ k, IsPerturbedEquilibrium G (η k) (bk k)) ∧
    ∀ J a, Filter.Tendsto (fun k => bk k J a) Filter.atTop (nhds (b J a))

/-- **Selten's theorem.** For a finite extensive game with perfect recall: every perturbed game
has an equilibrium and all its equilibria are completely mixed; a perfect equilibrium exists;
every perfect equilibrium is subgame perfect and Nash. Selten (1975),
https://doi.org/10.1007/bf01766400 -/
theorem_wanted selten_trembling_hand_perfect_equilibrium_existence
    [Fintype ι] [DecidableEq ι] [DecidableEq I] (G : FiniteExtensiveGame ι I A) :
    HasPerfectRecall G →
    (∀ η, IsPerturbation G η → (∃ b, IsPerturbedEquilibrium G η b) ∧
      ∀ b, IsPerturbedEquilibrium G η b → IsCompletelyMixed G b) ∧
    (∃ b, IsPerfectEquilibrium G b) ∧
    ∀ b, IsPerfectEquilibrium G b → IsSubgamePerfect G b ∧ IsNash G b

open Classical in
/-- P_b(info set of h) = ∑ of P_b(x) over decision nodes x with info x = info h.
Kreps–Wilson (1982), https://doi.org/10.2307/1912767 -/
noncomputable def infoProb (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (h : List A) : ℝ :=
  ∑ x ∈ G.hist, if (∃ j, IsDecision G x j) ∧ G.info x = G.info h then condProb G b [] x else 0

/-- Consistency: completely mixed profiles b k → b whose Bayes beliefs
P_(b k)(h) / P_(b k)(info set of h) converge to μ h at every decision node.
Kreps–Wilson (1982), https://doi.org/10.2307/1912767 -/
def IsConsistent (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) (μ : List A → ℝ) : Prop :=
  ∃ bk : ℕ → I → A → ℝ, (∀ k, IsBehaviorProfile G (bk k) ∧ IsCompletelyMixed G (bk k)) ∧
    (∀ J a, Filter.Tendsto (fun k => bk k J a) Filter.atTop (nhds (b J a))) ∧
    ∀ h i, IsDecision G h i → Filter.Tendsto
      (fun k => condProb G (bk k) [] h / infoProb G (bk k) h) Filter.atTop (nhds (μ h))

open Classical in
/-- π i (b | h, μ) = ∑ over x in the information set of h of μ x · contPayoff b x i.
Kreps–Wilson (1982), https://doi.org/10.2307/1912767 -/
noncomputable def beliefPayoff (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ)
    (μ : List A → ℝ) (h : List A) (i : ι) : ℝ :=
  ∑ x ∈ G.hist, if (∃ j, IsDecision G x j) ∧ G.info x = G.info h then
    μ x * contPayoff G b x i else 0

/-- Sequential equilibrium: (b, μ) consistent and sequentially rational, i.e.
π i (deviate i b b' | h, μ) ≤ π i (b | h, μ) at every decision node h of every i.
Kreps–Wilson (1982), https://doi.org/10.2307/1912767 -/
def IsSequentialEquilibrium (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ)
    (μ : List A → ℝ) : Prop :=
  IsBehaviorProfile G b ∧ IsConsistent G b μ ∧ ∀ h i, IsDecision G h i →
    ∀ b', IsBehaviorProfile G b' →
      beliefPayoff G (deviate G i b b') μ h i ≤ beliefPayoff G b μ h i

open Classical in
/-- The game G with terminal payoff vector v ∈ ℝ^(N × Z). Kreps–Wilson (1982),
https://doi.org/10.2307/1912767 -/
noncomputable def withPayoff (G : FiniteExtensiveGame ι I A) (v : ι → terminals G → ℝ) :
    FiniteExtensiveGame ι I A :=
  { G with payoff := fun i z => if hz : z ∈ terminals G then v i ⟨z, hz⟩ else 0 }

open Classical in
/-- The outcome distribution z ↦ P_b(z) on terminal histories (zero elsewhere).
Kreps–Wilson (1982), https://doi.org/10.2307/1912767 -/
noncomputable def outcomeDistribution (G : FiniteExtensiveGame ι I A) (b : I → A → ℝ) :
    List A → ℝ :=
  fun z => if z ∈ terminals G then condProb G b [] z else 0

/-- **Kreps–Wilson theorem.** For a finite extensive game with perfect recall: a sequential
equilibrium exists; every perfect equilibrium is part of one; sequential equilibria are subgame
perfect; off a closed Lebesgue-null set of payoff vectors the set of sequential equilibrium
outcome distributions is finite. Kreps–Wilson (1982), https://doi.org/10.2307/1912767 -/
theorem_wanted kreps_wilson_sequential_equilibrium_existence
    [Fintype ι] [DecidableEq ι] [DecidableEq I] (G : FiniteExtensiveGame ι I A) :
    HasPerfectRecall G →
    (∃ b μ, IsSequentialEquilibrium G b μ) ∧
    (∀ b, IsPerfectEquilibrium G b → ∃ μ, IsSequentialEquilibrium G b μ) ∧
    (∀ b μ, IsSequentialEquilibrium G b μ → IsSubgamePerfect G b) ∧
    ∃ C : Set (ι → terminals G → ℝ), IsClosed C ∧ volume C = 0 ∧ ∀ v ∉ C,
      {d | ∃ b μ, IsSequentialEquilibrium (withPayoff G v) b μ ∧
        d = outcomeDistribution (withPayoff G v) b}.Finite

variable {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)]

/-- The expectation ∑ s, (∏ j, τ j (s j)) H s with τ = update σ i (indicator of x), i.e.
H (x, σ -i). Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
def expectAgainst (H : (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) (i : ι) (x : S i) : ℝ :=
  ∑ s, (∏ j, Function.update σ i (fun y => if y = x then 1 else 0) j (s j)) * H s

/-- Mixed Nash equilibrium of a finite game G: σ i ∈ Δ(S i) and G i (x, σ -i) ≤ G i (σ) for
all i, x, where G i (σ) = ∑ s, (∏ j, σ j (s j)) G i s. Kohlberg–Mertens (1986),
https://doi.org/10.2307/1912320 -/
def IsNashMixed (G : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) : Prop :=
  (∀ j, σ j ∈ probSimplex (S j)) ∧
    ∀ i x, expectAgainst (G i) σ i x ≤ ∑ s, (∏ j, σ j (s j)) * G i s

/-- The equilibrium graph E = {(G, σ) | σ is a mixed Nash equilibrium of G}.
Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
def nashGraph (S : ι → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] :
    Set ((ι → (∀ j, S j) → ℝ) × (∀ j, S j → ℝ)) :=
  {p | IsNashMixed p.1 p.2}

/-- The average g i (x) = |S -i|⁻¹ ∑ over s with s i = x of G i s. Kohlberg–Mertens (1986),
https://doi.org/10.2307/1912320 -/
noncomputable def avgPayoff (G : ι → (∀ j, S j) → ℝ) (i : ι) (x : S i) : ℝ :=
  (∑ s : ∀ j, S j, if s i = x then G i s else 0) /
    ((∏ j ∈ Finset.univ.erase i, Fintype.card (S j) : ℕ) : ℝ)

/-- θ(G, σ) = (G̃, z) as a game: G̃ i s + z i (s i), where G̃ i s = G i s - g i (s i) and
z i (x) = σ i x + G i (x, σ -i). Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
noncomputable def kmTheta (G : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) : ι → (∀ j, S j) → ℝ :=
  fun i s => G i s - avgPayoff G i (s i) + (σ i (s i) + expectAgainst (G i) σ i (s i))

/-- The game G(δ, τ) whose payoff at s is G at the profile (1 - δ j) e(s j) + δ j τ j.
Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
def perturbedGame (G : ι → (∀ j, S j) → ℝ) (δ : ι → ℝ) (τ : ∀ j, S j → ℝ) :
    ι → (∀ j, S j) → ℝ :=
  fun i s => ∑ t, (∏ j, ((1 - δ j) * (if t j = s j then 1 else 0) + δ j * τ j (t j))) * G i t

/-- Stability property of a set T of profiles: for every ε > 0 there is δ₀ > 0 such that for
all completely mixed τ and all 0 < δ i < δ₀ some equilibrium of G(δ, τ) is ε-close to T.
Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
def IsStabilizing (G : ι → (∀ j, S j) → ℝ) (T : Set (∀ j, S j → ℝ)) : Prop :=
  ∀ ε > 0, ∃ δ₀ > 0, ∀ τ : ∀ j, S j → ℝ, (∀ j, τ j ∈ probSimplex (S j)) →
    (∀ j y, 0 < τ j y) → ∀ δ : ι → ℝ, (∀ j, 0 < δ j ∧ δ j < δ₀) →
      ∃ σ, IsNashMixed (perturbedGame G δ τ) σ ∧ ∃ t ∈ T, dist σ t < ε

/-- A stable set: a closed set of Nash equilibria of G with the stability property and minimal
among such closed sets. Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
def IsStableSet (G : ι → (∀ j, S j) → ℝ) (T : Set (∀ j, S j → ℝ)) : Prop :=
  IsClosed T ∧ (∀ σ ∈ T, IsNashMixed G σ) ∧ IsStabilizing G T ∧
    ∀ T' ⊆ T, IsClosed T' → IsStabilizing G T' → T' = T

/-- **Kohlberg–Mertens theorem.** θ is a homeomorphism of E onto the space of games whose inverse
takes nearest points of the simplices to the averages z i = g' i; the linear homotopy
(1 - t) p + t θ is proper, so the one-point extension of the projection p is homotopic to the
extension of θ, a homeomorphism h, and h⁻¹ ∘ p̄ is homotopic to the identity (p̄ has degree one
for the orientation induced by θ̄); the inverse recovers G i s = G' i s - σ i (s i) -
G̃' i (s i, σ -i); every game has a stable set inside one connected component of its
equilibria. Kohlberg–Mertens (1986), https://doi.org/10.2307/1912320 -/
theorem_wanted kohlberg_mertens_structure_theorem [∀ i, Nonempty (S i)] :
    (∃ e : nashGraph S ≃ₜ (ι → (∀ j, S j) → ℝ),
      (∀ x : nashGraph S, e x = kmTheta x.1.1 x.1.2) ∧
      (∀ G' i s, (e.symm G').1.1 i s = G' i s - (e.symm G').1.2 i (s i) -
        expectAgainst (fun t => G' i t - avgPayoff G' i (t i)) (e.symm G').1.2 i (s i)) ∧
      ∀ G' i, (e.symm G').1.2 i ∈ probSimplex (S i) ∧
        ∀ τ ∈ probSimplex (S i), ∑ y, (avgPayoff G' i y - (e.symm G').1.2 i y) ^ 2 ≤
          ∑ y, (avgPayoff G' i y - τ y) ^ 2) ∧
    IsProperMap (fun q : unitInterval × nashGraph S =>
      (1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • kmTheta q.2.1.1 q.2.1.2) ∧
    (∃ (P Θ : C(OnePoint (nashGraph S), OnePoint (ι → (∀ j, S j) → ℝ)))
      (h : OnePoint (nashGraph S) ≃ₜ OnePoint (ι → (∀ j, S j) → ℝ)),
      (∀ x : nashGraph S, P x = ((x.1.1 : ι → (∀ j, S j) → ℝ) : OnePoint _)) ∧
      P OnePoint.infty = OnePoint.infty ∧
      (∀ x : nashGraph S, Θ x = ((kmTheta x.1.1 x.1.2 : ι → (∀ j, S j) → ℝ) : OnePoint _)) ∧
      Θ OnePoint.infty = OnePoint.infty ∧ (∀ y, h y = Θ y) ∧ P.Homotopic Θ ∧
      ((⟨h.symm, h.symm.continuous⟩ : C(_, _)).comp P).Homotopic (ContinuousMap.id _)) ∧
    ∀ G : ι → (∀ j, S j) → ℝ, ∃ T, IsStableSet G T ∧
      ∃ σ ∈ T, T ⊆ connectedComponentIn {τ | IsNashMixed G τ} σ

/-- Regular equilibrium: with s̄ i in the support of σ i, the map F with F i (s̄ i) = ∑ y σ i y - 1
and F i x = σ i x (G i (x, σ -i) - G i (s̄ i, σ -i)) otherwise has bijective derivative at σ.
Harsanyi (1973), https://doi.org/10.1007/bf01737554 -/
def IsRegularNash (G : ι → (∀ j, S j) → ℝ) (σ : ∀ j, S j → ℝ) : Prop :=
  IsNashMixed G σ ∧ ∃ sb : ∀ j, S j, (∀ j, 0 < σ j (sb j)) ∧ Function.Bijective
    (fderiv ℝ (fun τ : ∀ j, S j → ℝ => fun i x => if x = sb i then ∑ y, τ i y - 1 else
      τ i x * (expectAgainst (G i) τ i x - expectAgainst (G i) τ i (sb i))) σ)

/-- The interim payoff of action x for observation θ in G^ε, given strategies β:
G i (x, σ̄ -i) + ε θ (x, σ̄ -i) with σ̄ j y = ∫ β j θ' y dν j. Harsanyi (1973),
https://doi.org/10.1007/bf01737554 -/
noncomputable def interimPayoff (G : ι → (∀ j, S j) → ℝ) (ε : ℝ)
    (ν : ι → Measure ((∀ j, S j) → ℝ)) (β : ∀ j, ((∀ j, S j) → ℝ) → S j → ℝ) (i : ι)
    (θ : (∀ j, S j) → ℝ) (x : S i) : ℝ :=
  let σb : ∀ j, S j → ℝ := fun j y => integral (ν j) (fun θ' => β j θ' y)
  expectAgainst (G i) σb i x + ε * expectAgainst θ σb i x

/-- Bayesian equilibrium of G^ε: each β i θ ∈ Δ(S i), measurable in θ, and for ν i-almost
every θ every action with β i θ x > 0 maximizes the interim payoff. Harsanyi (1973),
https://doi.org/10.1007/bf01737554 -/
def IsDisturbedBayesEq (G : ι → (∀ j, S j) → ℝ) (ε : ℝ) (ν : ι → Measure ((∀ j, S j) → ℝ))
    (β : ∀ j, ((∀ j, S j) → ℝ) → S j → ℝ) : Prop :=
  (∀ i θ, β i θ ∈ probSimplex (S i)) ∧ (∀ i x, Measurable fun θ => β i θ x) ∧
    ∀ i, Filter.Eventually (fun θ => ∀ x, 0 < β i θ x → ∀ y,
      interimPayoff G ε ν β i θ y ≤ interimPayoff G ε ν β i θ x) (ae (ν i))

/-- **Harsanyi's purification theorem.** With independent disturbances θ i having C¹ densities of
bounded support: for ε > 0 almost every type in every Bayesian equilibrium of G^ε has a unique,
pure best reply played with probability one; every regular equilibrium σ is the limit of pure
equilibria b^ε of G^ε, Pr(b^ε i (θ i) = x) → σ i x as ε → 0. Harsanyi (1973),
https://doi.org/10.1007/bf01737554 -/
theorem_wanted harsanyi_purification_theorem [∀ i, Nonempty (S i)] (G : ι → (∀ j, S j) → ℝ)
    (ν : ι → Measure ((∀ j, S j) → ℝ)) :
    (∀ i, IsProbabilityMeasure (ν i)) →
    (∀ i, ∃ f : ((∀ j, S j) → ℝ) → ℝ, ContDiff ℝ 1 f ∧ (∀ θ, 0 ≤ f θ) ∧
      Bornology.IsBounded {θ | f θ ≠ 0} ∧
      ν i = volume.withDensity fun θ => ENNReal.ofReal (f θ)) →
    (∀ ε > 0, ∀ β, IsDisturbedBayesEq G ε ν β → ∀ i, Filter.Eventually (fun θ => ∃ x,
      (∀ y, y ≠ x → interimPayoff G ε ν β i θ y < interimPayoff G ε ν β i θ x) ∧
        β i θ x = 1) (ae (ν i))) ∧
    ∀ σ, IsRegularNash G σ → ∃ εb > 0, ∃ b : ℝ → ∀ j, ((∀ j, S j) → ℝ) → S j,
      (∀ ε ∈ Set.Ioo 0 εb, (∀ i x, MeasurableSet {θ | b ε i θ = x}) ∧
        IsDisturbedBayesEq G ε ν fun j θ y => if b ε j θ = y then 1 else 0) ∧
      ∀ i x, Filter.Tendsto (fun ε => (ν i {θ | b ε i θ = x}).toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ i x))

end WantedExt.GameTheory.EquilibriumRefinementsPurificationWanted
